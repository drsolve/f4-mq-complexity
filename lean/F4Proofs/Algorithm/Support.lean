import F4Proofs.Foundations.Counts
import F4Proofs.Algorithm.PairOrder

namespace F4Support

open Finset
open Mono
open scoped Classical

variable {n : ℕ}

theorem trunc_dle_of_dvd {M t : Mono n} {ℓ : ℕ} (htM : t ≤ M) (htd : t.deg = ℓ) :
    dle (M.trunc ℓ) t := by
  classical
  by_cases hEq : M.trunc ℓ = t
  · exact Or.inr hEq
  refine Or.inl ?_
  have hle : ∀ k, t.suffix k ≤ (M.trunc ℓ).suffix k := by
    intro k
    rw [suffix_trunc]
    refine le_min (suffix_le_suffix htM k) ?_
    have := t.suffix_le_deg k
    omega
  set F : Finset ℕ :=
    (Finset.range n).filter (fun k => t.suffix k ≠ (M.trunc ℓ).suffix k) with hF
  have hFne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    apply hEq
    refine eq_of_suffix_eq (fun k => ?_)
    by_cases hkn : k < n
    · have := hemp (Finset.mem_range.mpr hkn)
      omega
    · rw [(M.trunc ℓ).suffix_of_le (Nat.le_of_not_lt hkn),
        t.suffix_of_le (Nat.le_of_not_lt hkn)]
  set k0 := F.max' hFne with hk0
  have hk0mem : k0 ∈ F := F.max'_mem hFne
  have hk0ne : t.suffix k0 ≠ (M.trunc ℓ).suffix k0 :=
    (Finset.mem_filter.mp hk0mem).2
  refine ⟨k0, lt_of_le_of_ne (hle k0) hk0ne, ?_⟩
  intro j hj
  by_cases hjn : n ≤ j
  · rw [(M.trunc ℓ).suffix_of_le hjn, t.suffix_of_le hjn]
  · replace hjn : j < n := by omega
    by_contra hne2
    have hjF : j ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjn, fun hc => hne2 hc.symm⟩
    have := F.le_max' j hjF
    omega

theorem minGen_notMem_of_lt (G : Pairs.GMUpdate n) {g w : Mono n}
    (hg : g ∈ G.gen) (hw : w ≤ g) (hne : w ≠ g) : w ∉ G.J := by
  intro hwJ
  obtain ⟨g', hg', hle⟩ := G.hgen_div hwJ
  have hgg : g' = g := G.hgen_min hg' hg (le_trans hle hw)
  subst hgg
  exact hne (le_antisymm hw hle)

theorem support_containment
    (G : Pairs.GMUpdate n) (Supp : Mono n → Set (Mono n))
    (hsupp : ∀ g t, t ∈ Supp g → dle t g)
    {d : ℕ} (hd : 2 ≤ d)
    (Lset : Set (Mono n))
    (hLset : ∀ L ∈ Lset, ∃ u v : Mono n,
      (u, v) ∈ G.Sel d ∧ L = Pairs.mlcm u v)
    (C : Finset (Mono n)) (τ : Mono n)
    (hτ : τ.deg = d - 2)
    (hCdeg : ∀ M ∈ C, M.deg = d)
    (hC : ∀ M ∈ C, Preproc Lset Supp M)
    (hmax : ∀ w : Mono n, w ∉ G.J → w.deg = d - 2 → dle w τ) :
    C ⊆ anchored d τ := by
  classical
  intro M hM
  obtain ⟨L, hLmem, hML⟩ := Preproc.dle_seed hsupp (hC M hM)
  obtain ⟨u, v, hsel, hLuv⟩ := hLset L hLmem
  subst hLuv
  obtain ⟨w, hwdeg, hwL, g, hg, a, hga, hwg⟩ := Pairs.seed_witness G hsel hd
  have hgg : g ∈ G.gen := by
    obtain ⟨hu, hv, _⟩ := G.hsel_gen hsel
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact hu
    · exact hv
  have hwle : w ≤ g := by
    intro i
    have hval : w i = g i - (if i = a then 1 else 0) := by simp only [hwg]
    rw [hval]
    exact Nat.sub_le _ _
  have hwne : w ≠ g := by
    intro hcon
    have h1 : w a = g a - 1 := by simp [hwg]
    rw [hcon] at h1
    omega
  have hwstd := minGen_notMem_of_lt G hgg hwle hwne
  refine Finset.mem_filter.mpr ⟨mem_degSlice.mpr (hCdeg M hM), ?_⟩
  exact dle_trans (dle_trunc hML (d-2))
    (dle_trans (trunc_dle_of_dvd hwL (by omega)) (hmax w hwstd (by omega)))

/-- The exact weighted fibre formula bounds every preprocessed support
contained in the anchored region. -/
theorem card_support_le_fibres {d : ℕ} (hd : 3 ≤ d)
    (C : Finset (Mono n)) (τ : Mono n) (hτ : τ.deg = d-2)
    (hsub : C ⊆ anchored d τ) :
    C.card ≤ ∑ w ∈ (degSlice n (d-2)).filter (fun w => dle w τ),
      (minIdx w + 2).choose 2 := by
  have hpos : ∀ w ∈ (degSlice n (d-2)).filter (fun w => dle w τ),
      ∃ i : Fin n, 0 < w i := by
    intro w hw
    have hwdeg := mem_degSlice.mp (Finset.mem_filter.mp hw).1
    exact Pairs.exists_pos_of_deg (by omega)
  have hne : ∀ M ∈ anchored d τ, ∃ i : Fin n, 0 < (M.trunc (d-2)) i := by
    intro M hM
    have hMdeg := mem_degSlice.mp (Finset.mem_filter.mp hM).1
    apply Pairs.exists_pos_of_deg
    rw [deg_trunc, hMdeg]
    omega
  exact (Finset.card_le_card hsub).trans_eq (card_anchored_eq' (by omega) τ hτ hne hpos)

/-- The candidate seeds E_d in the generator-dependent support corollary. -/
def generatorSeeds (G : Pairs.GMUpdate n) (d : ℕ) : Set (Mono n) :=
  {L | ∃ v ∈ G.gen, v.deg + 1 = d ∧ ∃ k t : Fin n,
    k.val < t.val ∧ 0 < v t ∧ L = fun i => v i + if i = k then 1 else 0}

/-- Every candidate seed, not only the selected ones, satisfies the tail bound. -/
theorem generator_seed_tail (G : Pairs.GMUpdate n) {d : ℕ} {L τ : Mono n}
    (hL : L ∈ generatorSeeds G d)
    (hmax : ∀ w : Mono n, w ∉ G.J → w.deg = d-2 → dle w τ) :
    dle (L.trunc (d-2)) τ := by
  obtain ⟨v, hv, hvd, k, t, _hkt, ht, rfl⟩ := hL
  let w : Mono n := fun i => if i = t then v i - 1 else v i
  have hwv : w ≤ v := by
    intro i
    simp only [w]
    split_ifs <;> omega
  have hwne : w ≠ v := by
    intro heq
    have he := congrFun heq t
    simp only [w, ite_true] at he
    omega
  have hwdeg : w.deg = d-2 := by
    have h := F4Support.deg_sub_single v t 1 ht
    change w.deg = v.deg - 1 at h
    omega
  have hwL : w ≤ (fun i => v i + if i = k then 1 else 0) := by
    intro i
    exact (hwv i).trans (Nat.le_add_right _ _)
  exact dle_trans (trunc_dle_of_dvd hwL hwdeg)
    (hmax w (minGen_notMem_of_lt G hv hwv hwne) hwdeg)

/-- Generator-dependent support: C_d lies in the segment ending at the
largest candidate seed, and this segment lies in the anchored region.
The maximum is supplied explicitly, so no nonempty-set convention is needed. -/
theorem generator_seed_support (G : Pairs.GMUpdate n)
    (Supp : Mono n → Set (Mono n))
    (hsupp : ∀ g t, t ∈ Supp g → dle t g)
    {d : ℕ} (Lset : Set (Mono n))
    (hLset : ∀ L ∈ Lset, ∃ u v : Mono n, (u, v) ∈ G.Sel d ∧
      u.deg ≤ v.deg ∧ (u.deg = v.deg → dle v u) ∧ L = Pairs.mlcm u v)
    (C : Finset (Mono n)) (M τ : Mono n)
    (hCdeg : ∀ u ∈ C, u.deg = d)
    (hC : ∀ u ∈ C, Preproc Lset Supp u)
    (hM : M ∈ generatorSeeds G d)
    (hMmax : ∀ L ∈ generatorSeeds G d, dle L M)
    (hmax : ∀ w : Mono n, w ∉ G.J → w.deg = d-2 → dle w τ) :
    C ⊆ (degSlice n d).filter (fun u => dle u M) ∧
      (degSlice n d).filter (fun u => dle u M) ⊆ anchored d τ := by
  constructor
  · intro u hu
    obtain ⟨L, hL, huL⟩ := Preproc.dle_seed hsupp (hC u hu)
    obtain ⟨v, w, hsel, hdegree, horder, rfl⟩ := hLset L hL
    obtain ⟨hwd, k, hseed, t, hkt, ht⟩ :=
      Pairs.type_one_later G hsel hdegree horder
    have hcand : Pairs.mlcm v w ∈ generatorSeeds G d :=
      ⟨w, (G.hsel_gen hsel).2.1, hwd, k, t, hkt, ht, hseed⟩
    exact Finset.mem_filter.mpr
      ⟨mem_degSlice.mpr (hCdeg u hu), dle_trans huL (hMmax _ hcand)⟩
  · intro u hu
    obtain ⟨hud, huM⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hud,
      dle_trans (dle_trunc huM (d-2)) (generator_seed_tail G hM hmax)⟩

/-- The cardinality comparison V_d ≤ |A_d|, with reached columns included. -/
theorem generator_seed_card {d : ℕ} (C : Finset (Mono n)) (M τ : Mono n)
    (hC : C ⊆ (degSlice n d).filter (fun u => dle u M))
    (hA : (degSlice n d).filter (fun u => dle u M) ⊆ anchored d τ) :
    C.card ≤ rankIn n n d M ∧ rankIn n n d M ≤ (anchored d τ).card := by
  simpa only [rankIn, slice_top] using
    And.intro (Finset.card_le_card hC) (Finset.card_le_card hA)

end F4Support
