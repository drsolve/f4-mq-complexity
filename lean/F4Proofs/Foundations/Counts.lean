import F4Proofs.Foundations.Monomials

namespace F4Support

open Finset
open Mono
open scoped Classical

variable {n : ℕ}

theorem deg_peel (t : Fin n) (g : Mono n) :
    g.deg = (∑ i ∈ univ.erase t, g i) + g t := by
  classical
  unfold Mono.deg
  rw [← Finset.sum_erase_add _ _ (mem_univ t)]

theorem deg_add_single (v : Mono n) (t : Fin n) (a : ℕ) :
    Mono.deg (fun i => v i + if i = t then a else 0) = v.deg + a := by
  classical
  show (∑ i, (v i + if i = t then a else 0)) = v.deg + a
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ t fun _ => a]
  simp [Mono.deg]

theorem deg_sub_single (w : Mono n) (t : Fin n) (a : ℕ) (h : a ≤ w t) :
    Mono.deg (fun i => if i = t then w i - a else w i) = w.deg - a := by
  classical
  have h1 := deg_peel t w
  have h2 := deg_peel t (fun i => if i = t then w i - a else w i)
  have hoff : ∑ i ∈ univ.erase t, (if i = t then w i - a else w i)
      = ∑ i ∈ univ.erase t, w i :=
    Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
  simp only at h2
  rw [hoff] at h2
  have h3 : Mono.deg (fun i => if i = t then w i - a else w i)
      = (∑ i ∈ univ.erase t, w i) + (w t - a) := by simpa using h2
  omega

def StarsBars (n : ℕ) : Prop :=
  ∀ j d : ℕ, j ≤ n → (slice n j d).card = (j + d - 1).choose d

theorem starsBars : StarsBars n := by
  intro j d hj
  let e : Fin j ↪ Fin n := Fin.castLEEmb hj
  let E : Finset (Fin n) := Finset.univ.map e
  have hEsub : E ⊆ (Finset.univ : Finset (Fin n)) := by
    intro i hi
    exact Finset.mem_univ i
  have hEzero {w : Mono n} (hw : inLevel j w) :
      ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ E → w i = 0 := by
    intro i hi hnot
    by_contra hne
    have hlt : (i : ℕ) < j := by
      by_contra hge
      exact hne (hw i (by omega))
    apply hnot
    simp only [E, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨⟨i, hlt⟩, by simp [e, Fin.ext_iff]⟩
  have hsum_map (w : Mono n) :
      (∑ i ∈ E, w i) = (∑ i : Fin j, w (e i)) := by
    simpa [E] using (Finset.sum_map (Finset.univ : Finset (Fin j)) e w)
  have hsum_restrict {w : Mono n} (hw : inLevel j w) :
      (∑ i : Fin j, w (e i)) = ∑ i : Fin n, w i := by
    rw [← hsum_map w]
    exact Finset.sum_subset hEsub (hEzero hw)
  have hsum_extend (v : Mono j) :
      (∑ i : Fin n, (if h : (i : ℕ) < j then v ⟨i, h⟩ else 0)) =
        ∑ i : Fin j, v i := by
    calc
      (∑ i : Fin n, (if h : (i : ℕ) < j then v ⟨i, h⟩ else 0)) =
          ∑ i ∈ E, (if h : (i : ℕ) < j then v ⟨i, h⟩ else 0) := by
            symm
            apply Finset.sum_subset hEsub
            intro i hi hnot
            by_cases hlt : (i : ℕ) < j
            · exfalso
              apply hnot
              simp only [E, Finset.mem_map, Finset.mem_univ, true_and]
              exact ⟨⟨i, hlt⟩, by simp [e, Fin.ext_iff]⟩
            · simp [hlt]
      _ = ∑ i : Fin j, (if h : (e i : ℕ) < j then v ⟨(e i : ℕ), h⟩ else 0) :=
            hsum_map (fun i => if h : (i : ℕ) < j then v ⟨i, h⟩ else 0)
      _ = ∑ i : Fin j, v i := by simp [e, Fin.val_castLE]
  have hcard : (degSlice j d).card = (slice n j d).card := by
    refine Finset.card_bij
      (fun (v : Mono j) _ => fun i => if h : (i : ℕ) < j then v ⟨i, h⟩ else 0) ?_ ?_ ?_
    · intro v hv
      rw [mem_slice]
      refine ⟨?_, ?_⟩
      · change (∑ i : Fin n, (if h : (i : ℕ) < j then v ⟨i, h⟩ else 0)) = d
        rw [hsum_extend]
        exact mem_degSlice.mp hv
      · intro i hi
        simp [inLevel, Nat.not_lt.mpr hi]
    · intro v hv w hw hEq
      funext i
      have hlt : (i : ℕ) < j := i.isLt
      have := congrFun hEq (e i)
      simpa [e, hlt] using this
    · intro w hw
      rw [mem_slice] at hw
      refine ⟨fun i => w (e i), ?_, ?_⟩
      · rw [mem_degSlice]
        change (∑ i : Fin j, w (e i)) = d
        rw [hsum_restrict hw.2]
        exact hw.1
      · funext i
        by_cases hlt : (i : ℕ) < j
        · have hi : i = e ⟨i, hlt⟩ := by simp [e, Fin.ext_iff]
          rw [hi]
          simp [hlt, e]
        · simp [hlt, hw.2 i (by omega)]
  rw [← hcard, card_degSlice]

theorem starsBars_top (d : ℕ) : (slice n n d).card = (n + d - 1).choose d := by
  rw [slice_top, card_degSlice]

theorem NN_eq (j d : ℕ) (hj : j ≤ n) :
    NN n j d = (j + d - 1).choose d :=
  starsBars j d hj

namespace Mono

noncomputable def minIdx (w : Mono n) : ℕ :=
  if h : ∃ i : Fin n, 0 < w i then
    (((univ.filter fun i : Fin n => 0 < w i).min'
      (by obtain ⟨i, hi⟩ := h; exact ⟨i, by simp [hi]⟩)) : Fin n)
  else n

theorem minIdx_lt {w : Mono n} (h : ∃ i : Fin n, 0 < w i) : minIdx w < n := by
  rw [minIdx, dif_pos h]
  exact Fin.is_lt _

theorem le_minIdx_of_pos {w : Mono n} {i : Fin n} (hi : 0 < w i) :
    minIdx w ≤ (i : ℕ) := by
  have h : ∃ i : Fin n, 0 < w i := ⟨i, hi⟩
  rw [minIdx, dif_pos h]
  exact (univ.filter fun t : Fin n => 0 < w t).min'_le i (by simp [hi])

theorem pos_at_minIdx {w : Mono n} (h : ∃ i : Fin n, 0 < w i) :
    0 < w ⟨minIdx w, minIdx_lt h⟩ := by
  have hmem := (univ.filter fun i : Fin n => 0 < w i).min'_mem
    (by obtain ⟨i, hi⟩ := h; exact ⟨i, by simp [hi]⟩)
  simp only [mem_filter, mem_univ, true_and] at hmem
  simpa [minIdx, dif_pos h] using hmem

theorem suffix_eq_deg_of_le_minIdx {w : Mono n} {k : ℕ} (hk : k ≤ minIdx w) :
    w.suffix k = w.deg := by
  classical
  have hsub : (univ.filter fun i : Fin n => k ≤ (i : ℕ)) ⊆ (univ : Finset (Fin n)) :=
    fun i _ => mem_univ i
  have hzero : ∀ i ∈ (univ : Finset (Fin n)),
      i ∉ (univ.filter fun i : Fin n => k ≤ (i : ℕ)) → w i = 0 := by
    intro i _ hi
    simp only [mem_filter, mem_univ, true_and, not_le] at hi
    by_contra hne
    have := le_minIdx_of_pos (Nat.pos_of_ne_zero hne)
    omega
  have key : (∑ i ∈ univ.filter fun i : Fin n => k ≤ (i : ℕ), w i)
      = ∑ i ∈ (univ : Finset (Fin n)), w i := Finset.sum_subset hsub hzero
  unfold Mono.suffix Mono.deg
  exact key

theorem suffix_lt_of_gt_minIdx {w : Mono n} (h : ∃ i : Fin n, 0 < w i)
    {k : ℕ} (hk : minIdx w < k) : w.suffix k < w.deg := by
  have hlt : minIdx w < n := minIdx_lt h
  have hpos : 0 < w ⟨minIdx w, hlt⟩ := pos_at_minIdx h
  have hsat : w.suffix (minIdx w) = w.deg := suffix_eq_deg_of_le_minIdx le_rfl
  have hstep : w.suffix (minIdx w) = w ⟨minIdx w, hlt⟩ + w.suffix (minIdx w + 1) :=
    w.suffix_succ hlt
  have hanti : w.suffix k ≤ w.suffix (minIdx w + 1) := w.suffix_anti hk
  omega

end Mono

open Mono

theorem cof_eq_slice (k : ℕ) :
    ((degSlice n 2).filter fun Q : Mono n => ∀ i : Fin n, 0 < Q i → (i : ℕ) ≤ k)
      = slice n (k + 1) 2 := by
  classical
  ext Q
  simp only [Finset.mem_filter, mem_degSlice, mem_slice, inLevel]
  constructor
  · rintro ⟨hd, hs⟩
    refine ⟨hd, fun i hi => ?_⟩
    by_contra hne
    have := hs i (Nat.pos_of_ne_zero hne)
    omega
  · rintro ⟨hd, hl⟩
    refine ⟨hd, fun i hi => ?_⟩
    by_contra hgt
    have : Q i = 0 := hl i (by omega)
    omega

theorem card_cof (w : Mono n) (hw : ∃ i : Fin n, 0 < w i) :
    ((degSlice n 2).filter fun Q : Mono n =>
        ∀ i : Fin n, 0 < Q i → (i : ℕ) ≤ minIdx w).card
      = (minIdx w + 2).choose 2 := by
  have hlt : minIdx w < n := minIdx_lt hw
  have harg : minIdx w + 1 + 2 - 1 = minIdx w + 2 := by omega
  rw [cof_eq_slice, starsBars (minIdx w + 1) 2 (show minIdx w + 1 ≤ n by omega), harg]

theorem cofactor_supp {ℓ : ℕ} {M : Mono n} (hMdeg : ℓ ≤ M.deg)
    (hex : ∃ t : Fin n, 0 < (M.trunc ℓ) t) {i : Fin n}
    (hi : (M.trunc ℓ) i < M i) :
    (i : ℕ) ≤ minIdx (M.trunc ℓ) := by
  classical
  by_contra hcon
  push Not at hcon
  have hPdeg : (M.trunc ℓ).deg = ℓ := by
    rw [deg_trunc, min_eq_right hMdeg]
  have hkey : ∀ k, minIdx (M.trunc ℓ) < k → M.suffix k = (M.trunc ℓ).suffix k := by
    intro k hk
    have hdrop : (M.trunc ℓ).suffix k < (M.trunc ℓ).deg := suffix_lt_of_gt_minIdx hex hk
    have hmin : (M.trunc ℓ).suffix k = min (M.suffix k) ℓ := suffix_trunc ℓ M k
    have hle : min (M.suffix k) ℓ ≤ M.suffix k := min_le_left _ _
    have hle' : min (M.suffix k) ℓ ≤ ℓ := min_le_right _ _
    rcases min_cases (M.suffix k) ℓ with ⟨he, _⟩ | ⟨he, _⟩
    · omega
    · omega
  have h3 := hkey (i : ℕ) hcon
  have h4 := hkey ((i : ℕ) + 1) (by omega)
  have e1 : M.suffix (i : ℕ) = M i + M.suffix ((i : ℕ) + 1) := by
    have h := M.suffix_succ i.isLt
    simpa using h
  have e2 : (M.trunc ℓ).suffix (i : ℕ)
      = (M.trunc ℓ) i + (M.trunc ℓ).suffix ((i : ℕ) + 1) := by
    have h := (M.trunc ℓ).suffix_succ i.isLt
    simpa using h
  omega

theorem trunc_add_mem {ℓ : ℕ} {w Q : Mono n} (hw : w.deg = ℓ)
    (hQ : ∀ i : Fin n, 0 < Q i → (i : ℕ) ≤ minIdx w) :
    Mono.trunc ℓ (fun i => w i + Q i) = w := by
  classical
  refine eq_of_suffix_eq fun k => ?_
  rw [suffix_trunc]
  have hsuffix : Mono.suffix (fun i => w i + Q i) k = w.suffix k + Q.suffix k :=
    suffix_add w Q k
  by_cases hk : k ≤ minIdx w
  · have hwk : w.suffix k = ℓ := by
      rw [suffix_eq_deg_of_le_minIdx hk, hw]
    have hge : ℓ ≤ Mono.suffix (fun i => w i + Q i) k := by
      rw [hsuffix, hwk]
      exact Nat.le_add_right _ _
    rw [min_eq_right hge, hwk]
  · push Not at hk
    have hQk : Q.suffix k = 0 := by
      unfold Mono.suffix
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_filter, mem_univ, true_and] at hi
      by_contra hne
      have := hQ i (Nat.pos_of_ne_zero hne)
      omega
    have hwk : w.suffix k ≤ ℓ := hw ▸ w.suffix_le_deg k
    rw [hsuffix, hQk, Nat.add_zero, min_eq_left hwk]

theorem card_anchored_eq {δ : ℕ} (hδ : 2 ≤ δ) (τ : Mono n) (hτ : τ.deg = δ - 2)
    (hne : ∀ M ∈ anchored δ τ, ∃ t : Fin n, 0 < (M.trunc (δ - 2)) t) :
    (anchored δ τ).card
      = ∑ w ∈ (degSlice n (δ - 2)).filter (fun w => dle w τ),
          ((degSlice n 2).filter fun Q : Mono n =>
              ∀ i : Fin n, 0 < Q i → (i : ℕ) ≤ minIdx w).card := by
  classical
  set ℓ := δ - 2 with hℓ
  set seg := (degSlice n ℓ).filter (fun w => dle w τ) with hseg
  set cof : Mono n → Finset (Mono n) := fun w =>
    (degSlice n 2).filter fun Q : Mono n =>
      ∀ i : Fin n, 0 < Q i → (i : ℕ) ≤ minIdx w with hcof
  have hinj : ∀ w : Mono n,
      Function.Injective (fun Q : Mono n => (fun i => w i + Q i : Mono n)) := by
    intro w Q Q' hQQ
    funext i
    have h : w i + Q i = w i + Q' i := congrFun hQQ i
    omega
  have hfib : anchored δ τ =
      seg.biUnion (fun w => (cof w).image (fun Q => fun i => w i + Q i)) := by
    ext M
    constructor
    · intro hM
      have hM' := Finset.mem_filter.mp hM
      have hMdeg : M.deg = δ := mem_degSlice.mp hM'.1
      have hMle : dle (M.trunc ℓ) τ := hM'.2
      have hdt : (M.trunc ℓ).deg = ℓ := by
        rw [deg_trunc, hMdeg, min_eq_right (by omega : ℓ ≤ δ)]
      have hle : M.trunc ℓ ≤ M := trunc_le ℓ M
      have hsum : (M.trunc ℓ).deg + (Mono.deg fun i => M i - (M.trunc ℓ) i) = M.deg := by
        show (M.trunc ℓ).deg + (∑ i, (M i - (M.trunc ℓ) i)) = M.deg
        unfold Mono.deg
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : (M.trunc ℓ) i ≤ M i := hle i
        omega
      have hcofdeg : Mono.deg (fun i => M i - (M.trunc ℓ) i) = 2 := by omega
      refine Finset.mem_biUnion.mpr ⟨M.trunc ℓ,
        Finset.mem_filter.mpr ⟨mem_degSlice.mpr hdt, hMle⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨fun i => M i - (M.trunc ℓ) i,
        Finset.mem_filter.mpr ⟨mem_degSlice.mpr hcofdeg, ?_⟩, ?_⟩
      · intro i hi
        have hi' : 0 < M i - (M.trunc ℓ) i := hi
        have hlt : (M.trunc ℓ) i < M i := by
          have := hle i
          omega
        exact cofactor_supp (by omega) (hne M hM) hlt
      · funext i
        show (M.trunc ℓ) i + (M i - (M.trunc ℓ) i) = M i
        exact Nat.add_sub_cancel' (hle i)
    · intro hM
      obtain ⟨w, hwseg, hMim⟩ := Finset.mem_biUnion.mp hM
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hMim
      have hwdeg : w.deg = ℓ := mem_degSlice.mp (Finset.mem_filter.mp hwseg).1
      have hQdeg : Q.deg = 2 := mem_degSlice.mp (Finset.mem_filter.mp hQ).1
      have hQsupp := (Finset.mem_filter.mp hQ).2
      refine Finset.mem_filter.mpr ⟨mem_degSlice.mpr ?_, ?_⟩
      · show Mono.deg (fun i => w i + Q i) = δ
        have hsum : Mono.deg (fun i => w i + Q i) = w.deg + Q.deg := by
          show (∑ i, (w i + Q i)) = w.deg + Q.deg
          unfold Mono.deg
          rw [Finset.sum_add_distrib]
        omega
      · rw [trunc_add_mem hwdeg hQsupp]
        exact (Finset.mem_filter.mp hwseg).2
  rw [hfib, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun w _ => ?_
    exact Finset.card_image_of_injective _ (hinj w)
  · intro w hw w' hw' hww
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro M hM hM'
    obtain ⟨Q, hQ, hMQ⟩ := Finset.mem_image.mp hM
    obtain ⟨Q', hQ', hMQ'⟩ := Finset.mem_image.mp hM'
    have hwdeg : w.deg = ℓ := mem_degSlice.mp (Finset.mem_filter.mp hw).1
    have hw'deg : w'.deg = ℓ := mem_degSlice.mp (Finset.mem_filter.mp hw').1
    have h1 : Mono.trunc ℓ M = w := by
      rw [← hMQ]
      exact trunc_add_mem hwdeg (Finset.mem_filter.mp hQ).2
    have h2 : Mono.trunc ℓ M = w' := by
      rw [← hMQ']
      exact trunc_add_mem hw'deg (Finset.mem_filter.mp hQ').2
    exact hww (h1.symm.trans h2)

theorem card_anchored_eq' {δ : ℕ} (hδ : 2 ≤ δ) (τ : Mono n)
    (hτ : τ.deg = δ - 2)
    (hne : ∀ M ∈ anchored δ τ, ∃ t : Fin n, 0 < (M.trunc (δ - 2)) t)
    (hpos : ∀ w ∈ (degSlice n (δ - 2)).filter (fun w => dle w τ), ∃ i : Fin n, 0 < w i) :
    (anchored δ τ).card
      = ∑ w ∈ (degSlice n (δ - 2)).filter (fun w => dle w τ),
          (minIdx w + 2).choose 2 := by
  rw [card_anchored_eq hδ τ hτ hne]
  exact Finset.sum_congr rfl fun w hw => card_cof w (hpos w hw)

theorem dlt_of_top {j : ℕ} {t : Fin n} (htv : (t : ℕ) = j - 1) (hj : 1 ≤ j)
    {w τ : Mono n} (hdeg : w.deg = τ.deg) (hwl : inLevel j w) (hτl : inLevel j τ)
    (htop : τ t < w t) : dlt w τ := by
  refine (dlt_iff_exists_exp hdeg).mpr ⟨t, htop, fun l hl => ?_⟩
  have hjl : j ≤ (l : ℕ) := by omega
  rw [hwl l hjl, hτl l hjl]

theorem rankIn_descent_eq {j d a : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) (hlt : a < d)
    {μ τ : Mono n} (hμl : inLevel (j - 1) μ)
    (hτ : ∀ i : Fin n, τ i = μ i + if (i : ℕ) = j - 1 then a else 0)
    (hτd : τ.deg = d) :
    rankIn n j d τ = NN n j (d - a - 1) + rankIn n (j - 1) (d - a) μ := by
  classical
  have htoplt : j - 1 < n := by omega
  set top : Fin n := ⟨j - 1, htoplt⟩ with htop
  have htopv : (top : ℕ) = j - 1 := rfl
  have hcond : ∀ i : Fin n, ((i : ℕ) = j - 1) ↔ i = top := by
    intro i
    constructor
    · intro h; exact Fin.ext (by rw [htopv, h])
    · intro h; subst h; rfl
  have hμtop : μ top = 0 := hμl top (by omega)
  have hτtop : τ top = a := by
    rw [hτ top]
    simp [htopv, hμtop]
  have hτl : inLevel j τ := by
    intro i hi
    rw [hτ i, hμl i (by omega), if_neg (by omega)]
  have hτ' : τ = fun i => μ i + (if i = top then a else 0) := by
    funext i
    rw [hτ i]
    congr 1
    simp [hcond i]
  have hμd : μ.deg + a = d := by
    have h := deg_add_single μ top a
    rw [← hτ'] at h
    omega
  set S := (slice n j d).filter (fun w => dle w τ) with hS
  have hge : ∀ w ∈ S, a ≤ w top := by
    intro w hw
    rw [hS, Finset.mem_filter, mem_slice] at hw
    obtain ⟨⟨hwd, hwl⟩, hwτ⟩ := hw
    by_contra hcontra
    push Not at hcontra
    have hτw : dlt τ w :=
      dlt_of_top htopv hj (by rw [hτd, hwd]) hτl hwl (by omega)
    rcases hwτ with h | h
    · exact dlt_asymm h hτw
    · subst h; exact dlt_irrefl _ hτw
  have himg2 : S.filter (fun w => w top = a)
      = ((slice n (j - 1) (d - a)).filter (fun u => dle u μ)).image
          (fun u => fun i => u i + if i = top then a else 0) := by
    ext w
    constructor
    · intro hw
      rw [Finset.mem_filter] at hw
      obtain ⟨hwS, hwtop⟩ := hw
      have hwS' := hwS
      rw [hS, Finset.mem_filter, mem_slice] at hwS'
      obtain ⟨⟨hwd, hwl⟩, hwτ⟩ := hwS'
      refine Finset.mem_image.mpr ⟨fun i => if i = top then 0 else w i,
        Finset.mem_filter.mpr ⟨mem_slice.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · -- degree `d - a`
        have heq : (fun i => if i = top then w i - a else w i)
            = (fun i : Fin n => if i = top then 0 else w i) := by
          funext i
          by_cases h : i = top <;> simp [h, hwtop]
        have hd' := deg_sub_single w top a (by omega)
        rw [heq, hwd] at hd'
        exact hd'
      · -- level `j - 1`
        intro i hi
        by_cases h : i = top
        · show (if i = top then 0 else w i) = 0
          rw [if_pos h]
        · have hiv : (i : ℕ) ≠ j - 1 := fun hc => h ((hcond i).mp hc)
          show (if i = top then 0 else w i) = 0
          rw [if_neg h]
          exact hwl i (by omega)
      · -- grevlex-below `μ`
        have hrec : (fun i => (if i = top then 0 else w i) + if i = top then a else 0) = w := by
          funext i
          by_cases h : i = top <;> simp [h, hwtop]
        refine (dle_add_iff (v := fun i => if i = top then a else 0)).mp ?_
        rw [hrec, ← hτ']
        exact hwτ
      · funext i
        show (if i = top then 0 else w i) + (if i = top then a else 0) = w i
        by_cases h : i = top <;> simp [h, hwtop]
    · intro hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      rw [Finset.mem_filter] at hu
      obtain ⟨huS, huμ⟩ := hu
      obtain ⟨hud, hul⟩ := mem_slice.mp huS
      have hutop : u top = 0 := hul top (by omega)
      have hdeg' : Mono.deg (fun i => u i + if i = top then a else 0) = d := by
        rw [deg_add_single u top a, hud]
        omega
      have hlev : inLevel j (fun i => u i + if i = top then a else 0) := by
        intro i hi
        have hne : i ≠ top := fun hc => by
          rw [hc] at hi; omega
        show u i + (if i = top then a else 0) = 0
        simp [hne, hul i (by omega : j - 1 ≤ (i : ℕ))]
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [hS]
        refine Finset.mem_filter.mpr ⟨mem_slice.mpr ⟨hdeg', hlev⟩, ?_⟩
        rw [hτ']
        exact dle_add_iff.mpr huμ
      · show u top + (if top = top then a else 0) = a
        rw [if_pos rfl, hutop]
        omega
  have himg1 : S.filter (fun w => ¬ w top = a)
      = (slice n j (d - a - 1)).image
          (fun v => fun i => v i + if i = top then a + 1 else 0) := by
    ext w
    constructor
    · intro hw
      rw [Finset.mem_filter] at hw
      obtain ⟨hwS, hwtop⟩ := hw
      have hge' : a + 1 ≤ w top := by
        have := hge w hwS
        omega
      have hwS' := hwS
      rw [hS, Finset.mem_filter, mem_slice] at hwS'
      obtain ⟨⟨hwd, hwl⟩, hwτ⟩ := hwS'
      refine Finset.mem_image.mpr ⟨fun i => if i = top then w i - (a + 1) else w i,
        mem_slice.mpr ⟨?_, ?_⟩, ?_⟩
      · have hd' := deg_sub_single w top (a + 1) hge'
        rw [hwd] at hd'
        exact hd'
      · intro i hi
        have hne : i ≠ top := fun hc => by rw [hc] at hi; omega
        show (if i = top then w i - (a + 1) else w i) = 0
        rw [if_neg hne]
        exact hwl i hi
      · funext i
        show (if i = top then w i - (a + 1) else w i) + (if i = top then a + 1 else 0) = w i
        by_cases h : i = top
        · have hwi : a + 1 ≤ w i := by rw [h]; exact hge'
          rw [if_pos h, if_pos h]
          omega
        · simp [h]
    · intro hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hvd, hvl⟩ := mem_slice.mp hv
      have hdeg' : Mono.deg (fun i => v i + if i = top then a + 1 else 0) = d := by
        rw [deg_add_single v top (a + 1), hvd]
        omega
      have hlev : inLevel j (fun i => v i + if i = top then a + 1 else 0) := by
        intro i hi
        have hne : i ≠ top := fun hc => by rw [hc] at hi; omega
        show v i + (if i = top then a + 1 else 0) = 0
        simp [hne, hvl i hi]
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [hS]
        refine Finset.mem_filter.mpr ⟨mem_slice.mpr ⟨hdeg', hlev⟩, Or.inl ?_⟩
        refine dlt_of_top htopv hj (by rw [hdeg', hτd]) hlev hτl ?_
        show τ top < v top + (if top = top then a + 1 else 0)
        rw [if_pos rfl, hτtop]
        omega
      · show ¬ (v top + (if top = top then a + 1 else 0) = a)
        rw [if_pos rfl]
        omega
  have hsplit :
      (S.filter fun w => w top = a).card + (S.filter fun w => ¬ w top = a).card
        = rankIn n j d τ := by
    rw [rankIn, ← hS]
    simpa using
      (Finset.card_filter_add_card_filter_not (s := S) (p := fun w => w top = a))
  have hinj2 : Function.Injective
      (fun u : Mono n => (fun i => u i + if i = top then a else 0 : Mono n)) := by
    intro x y hxy
    funext i
    have h : x i + (if i = top then a else 0) = y i + (if i = top then a else 0) :=
      congrFun hxy i
    by_cases hi : i = top
    · rw [if_pos hi] at h; omega
    · rw [if_neg hi] at h; omega
  have hinj1 : Function.Injective
      (fun v : Mono n => (fun i => v i + if i = top then a + 1 else 0 : Mono n)) := by
    intro x y hxy
    funext i
    have h : x i + (if i = top then a + 1 else 0) = y i + (if i = top then a + 1 else 0) :=
      congrFun hxy i
    by_cases hi : i = top
    · rw [if_pos hi] at h; omega
    · rw [if_neg hi] at h; omega
  have hcard2 : (S.filter fun w => w top = a).card = rankIn n (j - 1) (d - a) μ := by
    rw [himg2, Finset.card_image_of_injective _ hinj2, rankIn]
  have hcard1 : (S.filter fun w => ¬ w top = a).card = NN n j (d - a - 1) := by
    rw [himg1, Finset.card_image_of_injective _ hinj1, NN]
  omega

theorem rankIn_descent_top {j d : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) {τ : Mono n}
    {t : Fin n} (htv : (t : ℕ) = j - 1)
    (hτl : inLevel j τ) (hτd : τ.deg = d) (hτtop : τ t = d) :
    rankIn n j d τ = 1 := by
  classical
  have hzero : ∀ {g : Mono n}, g.deg = d → g t = d → ∀ i : Fin n, i ≠ t → g i = 0 := by
    intro g hgd hgt i hi
    have hpeel : g.deg = (∑ l ∈ univ.erase t, g l) + g t := deg_peel t g
    have hmem : i ∈ univ.erase t := Finset.mem_erase.mpr ⟨hi, mem_univ i⟩
    have hle : g i ≤ ∑ l ∈ univ.erase t, g l :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    omega
  have hsingle : (slice n j d).filter (fun w => dle w τ) = {τ} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, hwle⟩
      obtain ⟨hwd, hwl⟩ := mem_slice.mp hw
      have hwt : w t ≤ d := by
        have hb : w t ≤ w.deg := by
          unfold Mono.deg
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ t)
        omega
      rcases Nat.lt_or_ge (w t) d with hlt | hge
      · -- `w` is strictly smaller at the top index, hence strictly larger for grevlex
        exfalso
        have hsm : dlt τ w :=
          dlt_of_top htv hj (by rw [hτd, hwd]) hτl hwl (by omega)
        rcases hwle with h | h
        · exact dlt_asymm h hsm
        · subst h; exact dlt_irrefl _ hsm
      · have hwtop : w t = d := by omega
        funext i
        by_cases hi : i = t
        · rw [hi, hwtop, hτtop]
        · rw [hzero hwd hwtop i hi, hzero hτd hτtop i hi]
    · rintro rfl
      exact ⟨mem_slice.mpr ⟨hτd, hτl⟩, dle_refl _⟩
  rw [rankIn, hsingle, Finset.card_singleton]

theorem standard_mem_anchored {S : Set (Mono n)} {δ : ℕ} (hδ : 2 ≤ δ) {τ M : Mono n}
    (hmax : ∀ w ∈ S, w.deg = δ - 2 → dle w τ)
    (hMdeg : M.deg = δ)
    (hdiv : ∀ {t : Mono n}, t ≤ M → t ∈ S) :
    M ∈ anchored δ τ := by
  refine Finset.mem_filter.mpr ⟨mem_degSlice.mpr hMdeg, ?_⟩
  refine hmax _ (hdiv (trunc_le _ M)) ?_
  rw [deg_trunc, hMdeg, min_eq_right (by omega : δ - 2 ≤ δ)]

theorem card_cols_le_trivial (C : Finset (Mono n)) {δ : ℕ}
    (hCdeg : ∀ m ∈ C, m.deg = δ) : C.card ≤ (n + δ - 1).choose δ := by
  rw [← card_degSlice n δ]
  exact Finset.card_le_card fun m hm => mem_degSlice.mpr (hCdeg m hm)

inductive Preproc (L : Set (Mono n)) (Supp : Mono n → Set (Mono n)) :
    Mono n → Prop
  | seed {ℓ M : Mono n} (hℓ : ℓ ∈ L) (h : dle M ℓ) : Preproc L Supp M
  | step {u g t : Mono n} (hM : Preproc L Supp (fun i => g i + u i))
      (hg : t ∈ Supp g) : Preproc L Supp (fun i => t i + u i)

theorem Preproc.dle_seed {L : Set (Mono n)} {Supp : Mono n → Set (Mono n)}
    (hsupp : ∀ g t, t ∈ Supp g → dle t g)
    {M : Mono n} (h : Preproc L Supp M) :
    ∃ ℓ ∈ L, dle M ℓ := by
  induction h with
  | seed hℓ hM => exact ⟨_, hℓ, hM⟩
  | @step u g t hM hg ih =>
      obtain ⟨ℓ, hℓ, hle⟩ := ih
      have hstep : dle (fun i => t i + u i) (fun i => g i + u i) :=
        (dle_add_iff (a := t) (b := g) (v := u)).mpr (hsupp g t hg)
      exact ⟨ℓ, hℓ, dle_trans hstep hle⟩

end F4Support
