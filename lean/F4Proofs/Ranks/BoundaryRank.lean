import F4Proofs.Staircase.ThresholdCompression
import F4Proofs.Ranks.DivisorRank

namespace F4Support.SquareMQ
open Finset Mono
open scoped Classical
variable {m : ℕ}

/-- keep at positive height, with the H(-1)=0 convention. -/
noncomputable def keepAt (J : Set (Mono m)) (k : Fin m) (e : ℕ) : ℕ :=
  let p := mirrorIndex J k e
  (prefixSlice J (k.val+1) e).card - (if p=0 then 0 else (prefixSlice J (k.val+1) (p-1)).card)

private theorem mirror_le_degree (J : Set (Mono m)) (k : Fin m) (e : ℕ) : mirrorIndex J k e ≤ e :=
  Nat.find_min' _ (le_rfl : (prefixSlice J (k.val+1) e).card ≤ _)

theorem boundary_prefix_degree {J : Set (Mono m)} {k : Fin m} {v : Mono m}
    (hl : inLevel (k.val+1) v) (he : v k = thresholdAt J k v.deg) :
    prefixDegree v k.val = mirrorIndex J k v.deg := by
  have hs := prefix_at_successor v k
  have hz : v.suffix (k.val+1) = 0 := sum_eq_zero (fun i hi => hl i (mem_filter.mp hi).2)
  have full : prefixDegree v (k.val+1) = v.deg := by simp [prefixDegree, hz]
  have bound := mirror_le_degree J k v.deg
  unfold thresholdAt at he; omega

/-- Corollary 2a(1), the standard boundary at equality in the threshold. -/
theorem standard_boundary_rank {J : Set (Mono m)} (hJ : SquareStaircase J)
    {k : Fin m} {t : Mono m} (hl : inLevel (k.val+1) t) (hs : t ∉ J)
    (he : t k = thresholdAt J k t.deg) : potential J t k.val < keepAt J k t.deg := by
  have h := rank_lt_card hl hs
  rw [rank_eq_potential hJ (by omega) _ hl hs, potential, boundary_prefix_degree hl he] at h
  dsimp only [keepAt]; omega

/-- Corollary 2a(2), the generator boundary in the same rank coordinates. -/
theorem generator_boundary_rank {J : Set (Mono m)} (hJ : SquareStaircase J)
    {k : Fin m} {g : Mono m} (hl : inLevel (k.val+1) g) (hg : Minimal J g)
    (hp : 0 < g k) (he : g k = thresholdAt J k g.deg) :
    keepAt J k g.deg ≤ potential J g k.val := by
  have h := (minimal_rank_window hJ hg hl hp).1
  rw [potential, boundary_prefix_degree hl he] at h
  dsimp only [keepAt]; omega

/-- T1-Plus(1). A Config I witness cannot dominate a multiple of the
    generator prefix once the two keep values are in the blocking order. -/
theorem config_one_blocked {J : Set (Mono m)} (hJ : SquareStaircase J)
    {k : Fin m} {g q t : Mono m} (gs : g ∉ J) (ts : t ∉ J)
    (gl : inLevel (k.val+1) g) (ql : inLevel (k.val+1) q) (tl : inLevel (k.val+1) t)
    (hd : t.deg = g.deg+q.deg) {ky kz : ℕ}
    (gen : ky ≤ potential J g (k.val+1)) (wit : potential J t (k.val+1)+1 = kz)
    (cmp : kz ≤ ky) : ¬ dle (g+q) t := by
  intro h
  have le := divisor_rank_le hJ gs ts gl ql tl hd h
  omega

end F4Support.SquareMQ
