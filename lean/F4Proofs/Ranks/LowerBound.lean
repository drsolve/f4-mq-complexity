import F4Proofs.Staircase.Reflection
import F4Proofs.Staircase.LastBound

namespace F4Support.SquareMQ
open Mono Finset
open scoped Classical
variable {m : ℕ}

/-- Reflection at degree p+a gives a last-variable generator one step
    later when 2p+a is the number of variables. -/
theorem exists_reflected_generator {J : Set (Mono (m+1))} (hJ : SquareStaircase J)
    {p a : ℕ} (eq : 2*p+a=m+1) (nonempty : (prefixSlice J m p).Nonempty) :
    ∃ g, Minimal J g ∧ g.deg=p+a+1 ∧ 0 < g (Fin.last m) := by
  obtain ⟨s, hs⟩ := nonempty
  obtain ⟨sd, st, sl⟩ := mem_prefixSlice.mp hs
  let k := Fin.last m
  let w := lastString k s a
  have lower : m+1-(p+a) = p := by omega
  have power : 2*(p+a)-(m+1) = a := by omega
  have reflect := square_reflection hJ (p+a) (by omega) (by omega)
  rw [lower, power] at reflect
  have ws : w ∉ J := by
    have mem : w ∈ standardSlice J (p+a) := reflect ▸ mem_image.mpr
      ⟨s, mem_filter.mpr ⟨mem_degSlice.mpr sd,st⟩,rfl⟩
    exact (mem_filter.mp mem).2
  let g := timesVar k w
  have gd : g.deg = p+a+1 := by rw [show g.deg = w.deg+1 from deg_timesVar _ _,
    show w.deg = s.deg+a from string_degree _ _ _, sd]
  have last0 : s k = 0 := sl k le_rfl
  have gk : g k = a+1 := by simp [g, timesVar, w, string_apply, last0]
  have hin : g ∈ J := by
    by_contra hs'
    have bound := standard_last_power hJ hs'
    change 2*g.deg-(m+1) ≤ g k at bound
    omega
  exact ⟨g, minimal_of_times_last_mem hJ (k := k) (inLevel_top w) ws hin, gd, (show 0 < g k by omega)⟩

private theorem lower_prefix_nonempty {J : Set (Mono (m+1))} (hJ : SquareStaircase J)
    {p : ℕ} (hp : 0 < p) (hd : 2*p ≤ m+1) : (prefixSlice J m p).Nonempty := by
  obtain _ | b := p
  · omega
  have s := hilbert_prefix_difference hJ (Fin.last m) b
  simp only [Fin.val_last, prefix_top, hJ.2.2] at s
  apply card_pos.mp
  rw [s]
  apply Nat.sub_pos_of_lt
  have mul := Nat.choose_succ_right_eq (m+1) b
  have pos : 0 < (m+1).choose b := Nat.choose_pos (by omega)
  by_contra! hn
  have upper := Nat.mul_le_mul_right (b+1) hn
  have lt := Nat.mul_lt_mul_of_pos_left (show b+1 < m+1-b by omega) pos
  omega

/-- One reducer step reaches a standard multiple of any earlier variable
    from the seed formed with the same variable and a last-variable generator. -/
theorem standard_target_reached {J : Set (Mono (m+1))} (hJ : SquareStaircase J)
    {g w : Mono (m+1)} {e : ℕ} (hg : Minimal J g) (gd : g.deg=e) (hk : 0 < g (Fin.last m))
    (lo : 2 ≤ e) (hs : w ∉ J) (wd : w.deg=e) (i : Fin (m+1)) (hi : i < Fin.last m) :
    Reach J (e+1) (timesVar i w) := by
  have ord : dlt w g := by
    rcases dlt_trichotomy (wd.trans gd.symm) with lt | eq | gt
    · exact lt
    · exact False.elim (hs (eq ▸ hg.1))
    · exact False.elim (hs (hJ.2.1 _ hg _ (wd.trans gd.symm) gt))
  let x : Mono (m+1) := fun j => if j=i then 1 else 0
  have seed : Seed J (e+1) (g+x) := Or.inr ⟨g,hg,by omega,i,Fin.last m,hi,hk,rfl⟩
  exact Reach.step (q := x) (Reach.seed seed) hg (by omega) (by omega)
    (Or.inr ⟨wd.trans gd.symm, ord, Or.inl hs⟩)

private def pureLast (d : ℕ) : Mono (m+1) := fun i => if i=Fin.last m then d else 0

theorem lower_count {J : Set (Mono (m+1))} (hJ : SquareStaircase J)
    {p a : ℕ} (hp : 0 < p) (eq : 2*p+a=m+1) :
    (m+1).choose (p+a+2) - 1 ≤ (reachableSlice J (p+a+2)).card := by
  obtain ⟨g,hg,gd,hk⟩ := exists_reflected_generator hJ eq (lower_prefix_nonempty hJ hp (by omega))
  let d := p+a+2
  let S := standardSlice J d
  have incl : S.erase (pureLast d) ⊆ reachableSlice J d := by
    intro u hu
    obtain ⟨ne, mem⟩ := mem_erase.mp hu
    obtain ⟨hm, us⟩ := mem_filter.mp mem
    have ud := mem_degSlice.mp hm
    have existsVar : ∃ i : Fin (m+1), i < Fin.last m ∧ 0 < u i := by
      by_contra! none
      have hz (i : Fin (m+1)) (h : i ≠ Fin.last m) : u i = 0 := by
        have hi : i < Fin.last m := lt_of_le_of_ne (Fin.le_last i) h
        exact Nat.eq_zero_of_le_zero (none i hi)
      have sum : (∑ j ∈ univ.erase (Fin.last m), u j) = 0 :=
        sum_eq_zero fun j hj => hz j (mem_erase.mp hj).1
      have peel := F4Support.deg_peel (Fin.last m) u
      apply ne
      funext i
      by_cases hi : i=Fin.last m
      · subst i; simp [pureLast]; omega
      · simp [pureLast, hi, hz i hi]
    obtain ⟨i, hi, ui⟩ := existsVar
    let w : Mono (m+1) := fun j => if j=i then u j-1 else u j
    have ew : timesVar i w = u := by
      funext j; by_cases he : j=i
      · subst j; simp [timesVar, w]; omega
      · simp [timesVar, w, he]
    have le : w ≤ u := by intro j; by_cases he : j=i <;> simp [w, he]
    have wst : w ∉ J := fun h => us (hJ.1 w h u le)
    have wd := deg_timesVar i w
    rw [ew, ud] at wd
    apply mem_reachableSlice.mpr
    rw [← ew]
    apply standard_target_reached hJ hg gd hk (by omega) wst _ i hi
    change d = w.deg+1 at wd; unfold d at wd; omega
  have hcard : S.card = (m+1).choose d := hJ.2.2 d
  have less := card_le_card incl
  by_cases mem : pureLast d ∈ S
  · rw [card_erase_of_mem mem, hcard] at less
    exact less
  · rw [erase_eq_of_notMem mem, hcard] at less
    exact (Nat.sub_le _ _).trans less

end F4Support.SquareMQ
