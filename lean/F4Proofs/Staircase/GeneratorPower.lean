import F4Proofs.Staircase.LastBound

namespace F4Support.SquareMQ
open Mono Finset
open scoped Classical
variable {m : ℕ}

theorem generator_last_upper {J : Set (Mono (m+1))} (hJ : SquareStaircase J)
    {g : Mono (m+1)} (hg : Minimal J g) (hp : 0 < g (Fin.last m)) :
    g (Fin.last m) + (m+1) + 1 ≤ 2*g.deg := by
  let k := Fin.last m
  have exp_le : g k ≤ g.deg := single_le_sum (fun i _ => Nat.zero_le (g i)) (mem_univ k)
  by_cases hd : g.deg ≤ m+1
  · have win := minimal_rank_window hJ (k := k) hg (inLevel_top g) hp
    have slope := Nat.lt_of_le_of_lt win.1 win.2
    change (prefixSlice J (m+1) g.deg).card < (prefixSlice J (m+1) (g.deg-1)).card at slope
    simp only [prefix_top, hJ.2.2] at slope
    have high : m+1 < 2*g.deg := by
      by_contra! low
      have nz : 0 < g.deg := lt_of_lt_of_le hp exp_le
      have hlt : g.deg-1 < (m+1)/2 := by omega
      have h := Nat.choose_le_succ_of_lt_half_left hlt
      have heq : g.deg-1+1 = g.deg := by omega
      rw [heq] at h; omega
    let a := 2*g.deg-(m+1)
    by_contra! h
    have hak : a ≤ g k := by unfold a; change g k + _ + 1 > _ at h; omega
    let w : Mono (m+1) := fun i => if i = k then g i-a else g i
    have eq : lastString k w a = g := by
      funext i; rw [string_apply]
      by_cases he : i = k
      · subst i; simp [w, Nat.sub_add_cancel hak]
      · simp [w, he]
    have le : w ≤ g := by intro i; by_cases he : i = k <;> simp [w, he]
    have deg := string_degree k w a
    rw [eq] at deg
    have wd : w.deg = m+1-g.deg := by unfold a at deg; omega
    have st : w ∉ J := by
      intro hin
      have := congrArg Mono.deg (hg.2 w hin le)
      omega
    have mem : w ∈ standardSlice J (m+1-g.deg) := mem_filter.mpr ⟨mem_degSlice.mpr wd, st⟩
    have hmem : g ∈ standardSlice J g.deg := by
      rw [square_reflection hJ _ hd high.le]
      exact mem_image.mpr ⟨w, mem, eq⟩
    exact (mem_filter.mp hmem).2 hg.1
  · change g k + _ + 1 ≤ _; omega

/-- Cofactor compression at the last variable, Theorem 6 Step 2.1. -/
theorem compression_at_last_of_power {J : Set (Mono (m+1))} (hJ : SquareStaircase J)
    {q g : Mono (m+1)} {d : ℕ} (dg : (g+q).deg = d)
    (power : 2*(d-2)-(m+1) ≤ (g+q) (Fin.last m)) (hg : Minimal J g)
    (hlt : g.deg < d) (hp : 0 < g (Fin.last m)) : prefixDegree q m ≤ 2 := by
  have upper := generator_last_upper hJ hg hp
  change _ ≤ g (Fin.last m) + q (Fin.last m) at power
  have dsum : g.deg + q.deg = d := by simpa [Mono.deg, Finset.sum_add_distrib] using dg
  have tail := q.suffix_succ (Nat.lt_succ_self m)
  have hz : q.suffix (m+1) = 0 := q.suffix_of_le le_rfl
  have heq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m+1)) = Fin.last m := Fin.ext (by simp)
  have htail : q.suffix m = q (Fin.last m) := by simpa only [hz, Nat.add_zero, heq] using tail
  unfold prefixDegree
  omega

theorem compression_at_last {J : Set (Mono (m+1))} (hJ : SquareStaircase J)
    {q g : Mono (m+1)} {d : ℕ} (hr : Reach J d (g+q)) (hg : Minimal J g)
    (hlt : g.deg < d) (hp : 0 < g (Fin.last m)) : prefixDegree q m ≤ 2 :=
  compression_at_last_of_power hJ (reach_degree hr) (reach_last_power hJ hr) hg hlt hp

end F4Support.SquareMQ
