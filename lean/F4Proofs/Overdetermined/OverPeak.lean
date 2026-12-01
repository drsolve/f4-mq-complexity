import F4Proofs.Overdetermined.OverRestriction

namespace F4Support.SquareMQ.Over

open Mono Finset
open scoped Classical

/-- The maximum over degrees two through D+2, with explicit finite support. -/
noncomputable def reachPeak {m : ℕ} (J : Set (Mono m)) (D : ℕ) :=
  (range (D+1)).sup fun e => (reachableSlice J (e+2)).card

theorem empty_above {m d D : ℕ} {J : Set (Mono m)}
    (cap : ∀ v : Mono m, v ∉ J → v.deg ≤ D) (high : D+2<d) :
    reachableSlice J d = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨_,seed,_⟩ := reach_below_seed (mem_reachableSlice.mp hv)
  rcases seed with h | ⟨g,minimal,gd,i,k,lt,pos,_⟩
  · omega
  let w := g.trunc (d-2)
  have wd : w.deg=d-2 := by simp [w, min_eq_right (show d-2 ≤ g.deg by omega)]
  have ws : w ∉ J := by
    intro mem
    have eq := minimal.2 _ mem (trunc_le _ _)
    rw [eq] at wd; omega
  have := cap w ws; omega

private theorem times_extend {m s : ℕ} (hm : m ≤ s) (k : Fin m) (v : Mono m) :
    extend hm (timesVar k v) = timesVar (k.castLE hm) (extend hm v) := by
  funext i
  by_cases hi : i.val<m
  · simp [extend,timesVar,hi,Fin.ext_iff]
  · have ne : i ≠ k.castLE hm := fun e => hi (e ▸ k.isLt)
    simp [extend,timesVar,hi,ne]

private theorem exit_minimal {n s : ℕ} (hm : n+1 ≤ s) {A : Set (Mono s)} (hA : SquareStaircase A)
    {w : Mono (n+1)} (ws : w ∉ restrictIdeal hm A)
    (stop : timesVar (Fin.last n) w ∈ restrictIdeal hm A) :
    Minimal (restrictIdeal hm A) (timesVar (Fin.last n) w) := by
  apply (restrict_minimal hm).mpr
  change extend hm (timesVar (Fin.last n) w) ∈ A at stop
  rw [times_extend] at stop ⊢
  exact minimal_of_times_last_mem hA (extend_level hm w) ws stop

/-- Starts in a fixed degree have distinct last-variable chain exits. Their
multiples by the first variable give reachable seeds in at most D+1 degrees. -/
theorem chain_lower {n s D : ℕ} (hn : 0<n) (hm : n+1 ≤ s) {A : Set (Mono s)} (hA : SquareStaircase A)
    (cap : ∀ v : Mono (n+1), v ∉ restrictIdeal hm A → v.deg ≤ D) (t : ℕ) :
    (standardSlice (restrictIdeal hm A) t).card ≤ (D+1)*reachPeak (restrictIdeal hm A) D := by
  classical
  let J := restrictIdeal hm A
  let k := Fin.last n
  let S := standardSlice J t
  have exits (v : Mono (n+1)) (vs : v ∉ J) :
      ∃ a, lastString k v a ∉ J ∧ timesVar k (lastString k v a) ∈ J := by
    have someExit : ∃ a, lastString k v a ∈ J := by
      refine ⟨D+1,?_⟩
      by_contra h
      have lim := cap _ h
      rw [string_degree] at lim
      omega
    let b := Nat.find someExit
    have here : lastString k v b ∈ J := Nat.find_spec someExit
    cases eqn : b with
    | zero => rw [eqn] at here; exact (vs here).elim
    | succ a =>
      rw [eqn] at here
      exact ⟨a,Nat.find_min someExit (show a<b by omega),here⟩
  let a (v : Mono (n+1)) := if vs : v ∉ J then (exits v vs).choose else 0
  let w (v : Mono (n+1)) := lastString k v (a v)
  let g (v : Mono (n+1)) := timesVar k (w v)
  let seed (v : Mono (n+1)) := timesVar 0 (g v)
  have spec {v : Mono (n+1)} (vs : v ∉ J) : w v ∉ J ∧ g v ∈ J := by
    simpa only [w,g,a,dif_pos vs] using (exits v vs).choose_spec
  have incl : S.image seed ⊆ (range (D+1)).biUnion (fun e => reachableSlice J (e+2)) := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨_,vs⟩ := standard_mem.mp hv
    obtain ⟨standard,hit⟩ := spec vs
    refine mem_biUnion.mpr ⟨(w v).deg,mem_range.mpr (by have := cap _ standard; omega),
      mem_reachableSlice.mpr (Reach.seed (Or.inr ⟨g v,exit_minimal hm hA standard hit,?_,
      0,k,?_,?_,rfl⟩))⟩
    · simp [g,deg_timesVar]
    · change 0 < n; exact hn
    · simp [g,timesVar]
  have inj : Set.InjOn seed S := by
    intro v hv u hu eq
    have gw := timesVar_injective 0 eq
    have endpoints := timesVar_injective k gw
    have deg := congrArg Mono.deg endpoints
    change (lastString k v (a v)).deg=(lastString k u (a u)).deg at deg
    rw [string_degree,string_degree,(standard_mem.mp hv).1,(standard_mem.mp hu).1] at deg
    have ae := Nat.add_left_cancel deg
    change lastString k v (a v)=lastString k u (a u) at endpoints
    rw [ae] at endpoints
    exact string_injective k _ endpoints
  calc
    S.card = (S.image seed).card := (card_image_of_injOn inj).symm
    _ ≤ _ := card_le_card incl
    _ ≤ ∑ e ∈ range (D+1),(reachableSlice J (e+2)).card := card_biUnion_le
    _ ≤ ∑ _ ∈ range (D+1),reachPeak J D := sum_le_sum fun e he => le_sup
      (f := fun e => (reachableSlice J (e+2)).card) he
    _ = _ := by simp [J]

end F4Support.SquareMQ.Over
