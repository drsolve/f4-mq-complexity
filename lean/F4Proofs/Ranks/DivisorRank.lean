import F4Proofs.Mirror.MirrorIndex

namespace F4Support.SquareMQ
open Mono Finset
open scoped Classical
variable {m : ℕ}

theorem last_only_is_least {k : Fin m} {g q : Mono m} (hl : inLevel (k.val+1) q) :
    dle (lastString k g q.deg) (g+q) := by
  have hq : q k ≤ q.deg := single_le_sum (fun i _ => Nat.zero_le (q i)) (mem_univ k)
  by_cases eq : q k = q.deg
  · right
    funext i
    rw [string_apply]
    by_cases ik : i = k
    · subst i; simp [eq]
    · have peel := F4Support.deg_peel k q
      have le : q i ≤ ∑ j ∈ univ.erase k, q j :=
        single_le_sum (fun b _ => Nat.zero_le (q b)) (mem_erase.mpr ⟨ik, mem_univ _⟩)
      have hz : q i = 0 := by omega
      simp [ik, hz]
  · left
    apply (dlt_iff_exists_exp (by rw [string_degree]; simp [Mono.deg, sum_add_distrib])).2
    refine ⟨k, ?_, ?_⟩
    · rw [string_apply]; simp; omega
    · intro i hi
      have ne : i ≠ k := by intro he; subst i; omega
      have hz := hl i (by omega)
      simp [string_apply, ne, hz]

/-- If a last-variable extension of a standard monomial lies below a
    standard monomial of its degree in the same prefix, it survives. -/
theorem string_standard_below {J : Set (Mono m)} (hJ : SquareStaircase J)
    {k : Fin m} {g : Mono m} (st : g ∉ J) (gl : inLevel (k.val+1) g)
    (n : ℕ) {t : Mono m} (tl : inLevel (k.val+1) t) (ts : t ∉ J)
    (td : t.deg = g.deg+n) (le : dle (lastString k g n) t) : lastString k g n ∉ J := by
  induction n generalizing t with
  | zero => exact st
  | succ n ih =>
    let w := lastString k g n
    have wd : w.deg = g.deg+n := string_degree k g n
    have wl : inLevel (k.val+1) w := string_level n gl
    intro block
    by_cases wb : w ∈ J
    · have hp : 0 < t k := by
        by_contra! hz
        have free : inLevel k.val t := by
          intro i hi
          by_cases eq : i = k
          · subst i; omega
          · apply tl; omega
        have hh := (blocked_string hJ st gl n wb).2 t ts free
        change t.deg < w.deg at hh
        omega
      have mem : t ∈ prefixSlice J (k.val+1) ((g.deg+n)+1) := mem_prefixSlice.mpr ⟨td, ts, tl⟩
      obtain ⟨t₀, ht₀, rfl⟩ := divide_last hJ mem hp
      obtain ⟨ed, es, el⟩ := mem_prefixSlice.mp ht₀
      have lo : dle w t₀ := (dle_add_iff (v := fun i => if i = k then 1 else 0)).mp le
      exact (ih el es ed lo) wb
    · have hg := minimal_of_times_last_mem hJ wl wb block
      change dle (timesVar k w) t at le
      rcases le with ord | eq
      · exact ts (hJ.2.1 _ hg _ (by rw [deg_timesVar, wd]; exact td) ord)
      · exact ts (eq ▸ block)

/-- Lemma 2b, with no standardness assumption on the cofactor product g+q. -/
theorem divisor_rank_le {J : Set (Mono m)} (hJ : SquareStaircase J) {k : Fin m}
    {g q t : Mono m} (gs : g ∉ J) (ts : t ∉ J) (gl : inLevel (k.val+1) g)
    (ql : inLevel (k.val+1) q) (tl : inLevel (k.val+1) t)
    (hd : t.deg = g.deg+q.deg) (ord : dle (g+q) t) :
    potential J g (k.val+1) ≤ potential J t (k.val+1) := by
  let u := lastString k g q.deg
  have ou : dle u t := dle_trans (last_only_is_least ql) ord
  have ul : inLevel (k.val+1) u := string_level _ gl
  have us : u ∉ J := string_standard_below hJ gs gl _ tl ts hd ou
  have ud : u.deg = t.deg := (string_degree k g _).trans hd.symm
  rw [← string_potential J k g q.deg, ← rank_eq_potential hJ (by omega) u ul us,
    ← rank_eq_potential hJ (by omega) t tl ts]
  apply card_le_card
  intro a ha
  obtain ⟨hm, ho⟩ := mem_filter.mp ha
  rw [ud] at hm
  refine mem_filter.mpr ⟨hm, ?_⟩
  rcases ou with o | eq
  · exact dlt_trans ho o
  · exact eq ▸ ho

end F4Support.SquareMQ
