import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

open Finset

namespace F4Support

open scoped Classical

variable {n : ℕ}

abbrev Mono (n : ℕ) := Fin n → ℕ

namespace Mono

def deg (m : Mono n) : ℕ := ∑ i, m i

def suffix (m : Mono n) (k : ℕ) : ℕ :=
  ∑ i ∈ univ.filter fun i : Fin n => k ≤ (i : ℕ), m i

@[simp] theorem suffix_zero (m : Mono n) : m.suffix 0 = m.deg := by
  simp [suffix, deg]

theorem suffix_of_le (m : Mono n) {k : ℕ} (h : n ≤ k) : m.suffix k = 0 := by
  unfold suffix
  rw [filter_false_of_mem, sum_empty]
  exact fun i _ => Nat.not_le.mpr (lt_of_lt_of_le i.isLt h)

theorem suffix_succ (m : Mono n) {k : ℕ} (hk : k < n) :
    m.suffix k = m ⟨k, hk⟩ + m.suffix (k + 1) := by
  unfold suffix
  have hsplit : univ.filter (fun i : Fin n => k ≤ (i : ℕ)) =
      insert ⟨k, hk⟩ (univ.filter fun i : Fin n => k + 1 ≤ (i : ℕ)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [hsplit, sum_insert (by simp only [mem_filter, mem_univ, true_and]; omega)]

theorem suffix_anti (m : Mono n) : Antitone m.suffix := fun _ _ hab =>
  sum_le_sum_of_subset fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢; omega

theorem suffix_le_deg (m : Mono n) (k : ℕ) : m.suffix k ≤ m.deg := by
  simpa using m.suffix_anti (Nat.zero_le k)

theorem suffix_le_suffix {m M : Mono n} (h : m ≤ M) (k : ℕ) :
    m.suffix k ≤ M.suffix k :=
  sum_le_sum fun i _ => h i

theorem eq_of_suffix_eq {m m' : Mono n} (h : ∀ k, m.suffix k = m'.suffix k) :
    m = m' := by
  funext i
  have h1 := m.suffix_succ i.isLt
  have h2 := m'.suffix_succ i.isLt
  simp only [Fin.eta] at h1 h2
  have ha := h (i : ℕ)
  have hb := h ((i : ℕ) + 1)
  omega

def dlt (m m' : Mono n) : Prop :=
  ∃ k : ℕ, m'.suffix k < m.suffix k ∧ ∀ j, k < j → m.suffix j = m'.suffix j

def dle (m m' : Mono n) : Prop := dlt m m' ∨ m = m'

theorem dle_refl (m : Mono n) : dle m m := Or.inr rfl

theorem dlt_trans {a b c : Mono n} (h₁ : dlt a b) (h₂ : dlt b c) : dlt a c := by
  obtain ⟨k₁, hk₁, H₁⟩ := h₁
  obtain ⟨k₂, hk₂, H₂⟩ := h₂
  rcases lt_trichotomy k₁ k₂ with h | h | h
  · exact ⟨k₂, by rw [H₁ k₂ h]; exact hk₂,
      fun j hj => (H₁ j (h.trans hj)).trans (H₂ j hj)⟩
  · subst h
    exact ⟨k₁, hk₂.trans hk₁, fun j hj => (H₁ j hj).trans (H₂ j hj)⟩
  · exact ⟨k₁, by rw [← H₂ k₁ h]; exact hk₁,
      fun j hj => (H₁ j hj).trans (H₂ j (h.trans hj))⟩

theorem dle_trans {a b c : Mono n} (h₁ : dle a b) (h₂ : dle b c) : dle a c := by
  rcases h₁ with h₁ | rfl
  · rcases h₂ with h₂ | rfl
    · exact Or.inl (dlt_trans h₁ h₂)
    · exact Or.inl h₁
  · exact h₂

theorem dlt_iff_exists_exp {m m' : Mono n} (_hdeg : m.deg = m'.deg) :
    dlt m m' ↔
      ∃ i : Fin n, m' i < m i ∧ ∀ j : Fin n, (i : ℕ) < (j : ℕ) → m j = m' j := by
  constructor
  · rintro ⟨k, hk, H⟩
    have hkn : k < n := by
      by_contra h
      rw [m.suffix_of_le (Nat.le_of_not_lt h), m'.suffix_of_le (Nat.le_of_not_lt h)] at hk
      omega
    refine ⟨⟨k, hkn⟩, ?_, ?_⟩
    · have h1 := m.suffix_succ hkn
      have h2 := m'.suffix_succ hkn
      have h3 := H (k + 1) (Nat.lt_succ_self k)
      omega
    · intro j hj
      have h1 := m.suffix_succ j.isLt
      have h2 := m'.suffix_succ j.isLt
      simp only [Fin.eta] at h1 h2
      have h3 := H (j : ℕ) hj
      have h4 := H ((j : ℕ) + 1) (Nat.lt_trans hj (Nat.lt_succ_self _))
      rw [h1, h2, h4] at h3
      exact Nat.add_right_cancel h3
  · rintro ⟨i, hi, H⟩
    refine ⟨(i : ℕ), ?_, ?_⟩
    · have hsuf : m.suffix ((i : ℕ) + 1) = m'.suffix ((i : ℕ) + 1) := by
        unfold suffix
        refine sum_congr rfl fun j hj => H j ?_
        have := (mem_filter.mp hj).2
        omega
      have h1 := m.suffix_succ i.isLt
      have h2 := m'.suffix_succ i.isLt
      simp only [Fin.eta] at h1 h2
      omega
    · intro j hj
      unfold suffix
      refine sum_congr rfl fun a ha => H a ?_
      have := (mem_filter.mp ha).2
      omega

def trunc (ℓ : ℕ) (m : Mono n) : Mono n :=
  fun i => min (m.suffix (i : ℕ)) ℓ - min (m.suffix ((i : ℕ) + 1)) ℓ

theorem suffix_trunc (ℓ : ℕ) (m : Mono n) :
    ∀ k, (m.trunc ℓ).suffix k = min (m.suffix k) ℓ := by
  suffices H : ∀ t k, n ≤ k + t → (m.trunc ℓ).suffix k = min (m.suffix k) ℓ from
    fun k => H n k (by omega)
  intro t
  induction t with
  | zero =>
    intro k hk
    rw [(m.trunc ℓ).suffix_of_le (by omega), m.suffix_of_le (by omega)]
    simp
  | succ t ih =>
    intro k hk
    by_cases h : n ≤ k
    · rw [(m.trunc ℓ).suffix_of_le h, m.suffix_of_le h]; simp
    · have hk : k < n := Nat.lt_of_not_ge h
      rw [(m.trunc ℓ).suffix_succ hk, ih (k + 1) (by omega)]
      have hmono := m.suffix_anti (Nat.le_succ k)
      show min (m.suffix k) ℓ - min (m.suffix (k + 1)) ℓ + min (m.suffix (k + 1)) ℓ
          = min (m.suffix k) ℓ
      exact Nat.sub_add_cancel (by simpa using min_le_min hmono le_rfl)

@[simp] theorem deg_trunc (ℓ : ℕ) (m : Mono n) : (m.trunc ℓ).deg = min m.deg ℓ := by
  rw [← suffix_zero, suffix_trunc, suffix_zero]

theorem trunc_le (ℓ : ℕ) (m : Mono n) : m.trunc ℓ ≤ m := by
  intro i
  have h1 := m.suffix_succ i.isLt
  simp only [Fin.eta] at h1
  have h2 := m.suffix_anti (Nat.le_succ (i : ℕ))
  simp only [trunc]
  omega

theorem trunc_trunc {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') (m : Mono n) :
    (m.trunc ℓ').trunc ℓ = m.trunc ℓ := by
  funext i
  simp only [trunc, suffix_trunc]
  omega

theorem trunc_of_deg_le {ℓ : ℕ} (m : Mono n) (h : m.deg ≤ ℓ) : m.trunc ℓ = m := by
  funext i
  have h1 := m.suffix_le_deg (i : ℕ)
  have h2 := m.suffix_le_deg ((i : ℕ) + 1)
  have h3 := m.suffix_succ i.isLt
  simp only [Fin.eta] at h3
  simp only [trunc]
  omega

theorem dlt_trunc {m m' : Mono n} (h : dlt m m') (ℓ : ℕ)
    (hne : m.trunc ℓ ≠ m'.trunc ℓ) : dlt (m.trunc ℓ) (m'.trunc ℓ) := by
  have hzero : ∀ k, n ≤ k → m.suffix k = 0 ∧ m'.suffix k = 0 := fun k hk =>
    ⟨m.suffix_of_le hk, m'.suffix_of_le hk⟩
  have hsne : ((range n).filter fun k =>
      min (m.suffix k) ℓ ≠ min (m'.suffix k) ℓ).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hemp
    apply hne
    apply eq_of_suffix_eq
    intro k
    rw [suffix_trunc, suffix_trunc]
    rcases Nat.lt_or_ge k n with hk | hk
    · by_contra hne'
      exact hemp (mem_range.mpr hk) hne'
    · rw [(hzero k hk).1, (hzero k hk).2]
  set s := (range n).filter fun k =>
      min (m.suffix k) ℓ ≠ min (m'.suffix k) ℓ with hs
  set K := s.max' hsne with hKdef
  have hKs : K ∈ s := s.max'_mem hsne
  have hKne : min (m.suffix K) ℓ ≠ min (m'.suffix K) ℓ := (mem_filter.mp hKs).2
  have hGeq : ∀ j, K < j → min (m.suffix j) ℓ = min (m'.suffix j) ℓ := by
    intro j hj
    by_cases hjn : n ≤ j
    · rw [(hzero j hjn).1, (hzero j hjn).2]
    · have hjn' : j < n := Nat.lt_of_not_ge hjn
      by_contra hne'
      have hjs : j ∈ s := mem_filter.mpr ⟨mem_range.mpr hjn', hne'⟩
      exact absurd (s.le_max' j hjs) (by omega)
  have hFKne : m.suffix K ≠ m'.suffix K := fun hEq => hKne (by rw [hEq])
  have hFeq : ∀ j, K < j → m.suffix j = m'.suffix j := by
    intro j hj
    by_contra hne'
    by_cases hjn : n ≤ j
    · exact hne' (by rw [(hzero j hjn).1, (hzero j hjn).2])
    · -- Equal mins but unequal values force both sides to be `≥ ℓ`;
      have hG := hGeq j hj
      have h1 : m.suffix j ≤ m.suffix K := m.suffix_anti (le_of_lt hj)
      have h2 : m'.suffix j ≤ m'.suffix K := m'.suffix_anti (le_of_lt hj)
      exact hKne (by omega)
  obtain ⟨k₁, hk₁, H₁⟩ := h
  have hFK : m'.suffix K < m.suffix K := by
    rcases lt_trichotomy k₁ K with hc | hc | hc
    · exact absurd (H₁ K hc) hFKne
    · exact hc ▸ hk₁
    · exact absurd (hFeq k₁ hc) (by omega)
  refine ⟨K, ?_, ?_⟩
  · rw [suffix_trunc, suffix_trunc]; omega
  · intro j hj
    rw [suffix_trunc, suffix_trunc]
    exact hGeq j hj

theorem dle_trunc {m m' : Mono n} (h : dle m m') (ℓ : ℕ) :
    dle (m.trunc ℓ) (m'.trunc ℓ) := by
  rcases h with h | rfl
  · by_cases hne : m.trunc ℓ = m'.trunc ℓ
    · exact Or.inr hne
    · exact Or.inl (dlt_trunc h ℓ hne)
  · exact Or.inr rfl

end Mono

open Mono

def degSlice (n d : ℕ) : Finset (Mono n) := Finset.Nat.antidiagonalTuple n d

theorem mem_degSlice {d : ℕ} {m : Mono n} : m ∈ degSlice n d ↔ m.deg = d :=
  Finset.Nat.mem_antidiagonalTuple

theorem sum_choose_pred (n : ℕ) : ∀ d : ℕ,
    ∑ j ∈ Finset.range (d + 1), (n + j - 1).choose j = (n + d).choose d := by
  intro d
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : n + (d + 1) - 1 = n + d := by omega
    have h2 : n + (d + 1) = (n + d) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ]

theorem card_degSlice (n d : ℕ) : (degSlice n d).card = (n + d - 1).choose d := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero =>
      have hset : degSlice 0 0 = {(fun i => i.elim0 : Mono 0)} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
        · exact mem_degSlice.mpr (by simp [Mono.deg])
        · intro m _
          funext i
          exact i.elim0
      simp [hset]
    | succ d =>
      have hset : degSlice 0 (d + 1) = ∅ := by
        ext m
        simp [mem_degSlice, Mono.deg]
      rw [hset, Finset.card_empty]
      have h : 0 + (d + 1) - 1 = d := by omega
      rw [h, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self d)]
  | succ n ih =>
    have hbij : (degSlice (n + 1) d).card
        = ((Finset.range (d + 1)).sigma fun k => degSlice n (d - k)).card := by
      refine Finset.card_bij'
        (i := fun m _ => (⟨m 0, Fin.tail m⟩ : Σ _ : ℕ, Mono n))
        (j := fun p _ => Fin.cons p.1 p.2)
        ?_ ?_ ?_ ?_
      · intro m hm
        have hd : Mono.deg m = d := mem_degSlice.mp hm
        have hsplit : Mono.deg m = m 0 + Mono.deg (Fin.tail m) := by
          unfold Mono.deg
          rw [Fin.sum_univ_succ]
          rfl
        have hm0le : m 0 ≤ d := by omega
        have htail : Mono.deg (Fin.tail m) = d - m 0 := by omega
        exact Finset.mem_sigma.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm0le), mem_degSlice.mpr htail⟩
      · intro p hp
        obtain ⟨hk, ht⟩ := Finset.mem_sigma.mp hp
        have hk' : p.1 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have ht' : Mono.deg p.2 = d - p.1 := mem_degSlice.mp ht
        have hcons : Mono.deg (Fin.cons p.1 p.2 : Mono (n + 1)) = p.1 + Mono.deg p.2 := by
          unfold Mono.deg
          rw [Fin.sum_univ_succ]
          rfl
        exact mem_degSlice.mpr (by omega)
      · intro m hm
        exact Fin.cons_self_tail m
      · intro p hp
        rcases p with ⟨k, t⟩
        simp
    rw [hbij, Finset.card_sigma]
    have hterm : ∀ k ∈ Finset.range (d + 1),
        (degSlice n (d - k)).card = (n + (d - k) - 1).choose (d - k) :=
      fun k _ => ih (d - k)
    rw [Finset.sum_congr rfl hterm]
    have hrefl : ∑ k ∈ Finset.range (d + 1), (n + (d - k) - 1).choose (d - k)
        = ∑ j ∈ Finset.range (d + 1), (n + j - 1).choose j := by
      have h := Finset.sum_range_reflect
        (fun j => (n + j - 1).choose j) (d + 1)
      simpa [Nat.add_sub_cancel] using h
    rw [hrefl, sum_choose_pred]
    congr 1
    omega

noncomputable def rank (τ : Mono n) : ℕ :=
  ((degSlice n τ.deg).filter fun w => dle w τ).card

noncomputable def anchored (δ : ℕ) (τ : Mono n) : Finset (Mono n) :=
  (degSlice n δ).filter fun m => dle (m.trunc (δ - 2)) τ

def move (w : Mono n) (i k : Fin n) : Mono n :=
  fun j => if j = i then w i - 1 else if j = k then w k + 1 else w j

/-- Exchange closure toward larger indices, as for standard monomial sets.
Ideal strong stability has the opposite direction; see `Pairs.IdealStable`. -/
def StandardExchangeClosed (S : Set (Mono n)) : Prop :=
  ∀ ⦃w⦄, w ∈ S → ∀ ⦃i k : Fin n⦄, i < k → 0 < w i → move w i k ∈ S

theorem sum_mul_move (c : Fin n → ℕ) (w : Mono n) {i k : Fin n}
    (hik : i ≠ k) (hi : 0 < w i) :
    (∑ j, c j * move w i k j) + c i = (∑ j, c j * w j) + c k := by
  have himem : i ∈ (univ : Finset (Fin n)).erase k := by
    simp [Finset.mem_erase, hik]
  have peel : ∀ f : Fin n → ℕ,
      ∑ j, f j = (∑ j ∈ (univ.erase k).erase i, f j) + f i + f k := by
    intro f
    rw [← Finset.sum_erase_add _ _ (mem_univ k), ← Finset.sum_erase_add _ _ himem]
  rw [peel fun j => c j * move w i k j, peel fun j => c j * w j]
  have hrest : ∑ j ∈ (univ.erase k).erase i, c j * move w i k j
      = ∑ j ∈ (univ.erase k).erase i, c j * w j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp [move, hji, hjk]
  have hmi : move w i k i = w i - 1 := by simp [move]
  have hmk : move w i k k = w k + 1 := by simp [move, Ne.symm hik]
  have hci : c i * (w i - 1) + c i = c i * w i := by
    have h1 : w i - 1 + 1 = w i := Nat.succ_pred_eq_of_pos hi
    calc c i * (w i - 1) + c i = c i * (w i - 1 + 1) := by ring
      _ = c i * w i := by rw [h1]
  have hck : c k * (w k + 1) = c k * w k + c k := by ring
  rw [hrest, hmi, hmk, hck, ← hci]
  ring

theorem deg_move (w : Mono n) {i k : Fin n} (hik : i ≠ k) (hi : 0 < w i) :
    (move w i k).deg = w.deg := by
  have h := sum_mul_move (fun _ => 1) w hik hi
  simp only [one_mul] at h
  unfold Mono.deg
  omega

theorem weight_move (w : Mono n) {i k : Fin n} (hik : (i : ℕ) < (k : ℕ))
    (hi : 0 < w i) :
    (∑ j : Fin n, ((j : ℕ) + 1) * w j) < ∑ j : Fin n, ((j : ℕ) + 1) * move w i k j := by
  have hne : i ≠ k := fun h => by subst h; omega
  have h := sum_mul_move (fun j => (j : ℕ) + 1) w hne hi
  omega

theorem move_le {w M : Mono n} (hwM : w ≤ M) {i k : Fin n} (hk : w k < M k) :
    move w i k ≤ M := by
  intro j
  by_cases hji : j = i
  · subst hji
    simp only [move]
    exact le_trans (Nat.sub_le _ _) (hwM j)
  · by_cases hjk : j = k
    · subst hjk
      simp only [move, if_neg hji]
      exact Nat.succ_le_of_lt hk
    · simp only [move, if_neg hji, if_neg hjk]
      exact hwM j

namespace Mono

theorem dlt_irrefl (m : Mono n) : ¬ dlt m m := by
  rintro ⟨k, hk, -⟩; omega

theorem dlt_asymm {a b : Mono n} (h : dlt a b) : ¬ dlt b a :=
  fun h' => dlt_irrefl a (dlt_trans h h')

theorem dlt_trichotomy {a b : Mono n} (_hdeg : a.deg = b.deg) :
    dlt a b ∨ a = b ∨ dlt b a := by
  by_cases hab : a = b
  · exact Or.inr (Or.inl hab)
  have hzero : ∀ k, n ≤ k → a.suffix k = b.suffix k := fun k hk => by
    rw [a.suffix_of_le hk, b.suffix_of_le hk]
  have hsne : ((range n).filter fun k => a.suffix k ≠ b.suffix k).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hemp
    refine hab (eq_of_suffix_eq fun k => ?_)
    rcases Nat.lt_or_ge k n with hk | hk
    · by_contra h; exact hemp (mem_range.mpr hk) h
    · exact hzero k hk
  set s := (range n).filter fun k => a.suffix k ≠ b.suffix k with hs
  have hKmem : s.max' hsne ∈ s := s.max'_mem hsne
  set K := s.max' hsne with hK
  have hKne : a.suffix K ≠ b.suffix K := (mem_filter.mp hKmem).2
  have hbeyond : ∀ j, K < j → a.suffix j = b.suffix j := by
    intro j hj
    by_cases hjn : n ≤ j
    · exact hzero j hjn
    · have hjn' : j < n := Nat.lt_of_not_ge hjn
      by_contra hne'
      exact absurd (s.le_max' j (mem_filter.mpr ⟨mem_range.mpr hjn', hne'⟩))
        (by omega)
  rcases lt_or_gt_of_ne hKne with h | h
  · exact Or.inr (Or.inr ⟨K, h, fun j hj => (hbeyond j hj).symm⟩)
  · exact Or.inl ⟨K, h, hbeyond⟩

theorem exists_dle_max {d : ℕ} {B : Finset (Mono n)} (hne : B.Nonempty)
    (hdeg : ∀ m ∈ B, m.deg = d) : ∃ τ ∈ B, ∀ w ∈ B, dle w τ := by
  classical
  induction B using Finset.induction_on with
  | empty => exact absurd hne (by simp)
  | @insert a B ha ih =>
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · refine ⟨a, mem_insert_self _ _, fun w hw => ?_⟩
      rcases mem_insert.mp hw with rfl | hw
      · exact dle_refl _
      · exact absurd hw (by simp)
    · obtain ⟨τ, hτ, hmax⟩ := ih hBne fun m hm => hdeg m (mem_insert_of_mem hm)
      have hda : a.deg = τ.deg := by
        rw [hdeg a (mem_insert_self a B), hdeg τ (mem_insert_of_mem hτ)]
      rcases dlt_trichotomy hda with h | h | h
      · refine ⟨τ, mem_insert_of_mem hτ, fun w hw => ?_⟩
        rcases mem_insert.mp hw with rfl | hw
        · exact Or.inl h
        · exact hmax w hw
      · subst h
        refine ⟨a, mem_insert_self _ _, fun w hw => ?_⟩
        rcases mem_insert.mp hw with rfl | hw
        · exact dle_refl _
        · exact hmax w hw
      · refine ⟨a, mem_insert_self _ _, fun w hw => ?_⟩
        rcases mem_insert.mp hw with rfl | hw
        · exact dle_refl _
        · exact dle_trans (hmax w hw) (Or.inl h)

theorem suffix_add (a v : Mono n) (k : ℕ) :
    Mono.suffix (fun i => a i + v i) k = a.suffix k + v.suffix k := by
  unfold Mono.suffix
  rw [← Finset.sum_add_distrib]

theorem dlt_add_iff {a b v : Mono n} :
    dlt (fun i => a i + v i) (fun i => b i + v i) ↔ dlt a b := by
  unfold dlt
  constructor
  · rintro ⟨k, hk, H⟩
    refine ⟨k, ?_, fun j hj => ?_⟩
    · rw [suffix_add, suffix_add] at hk; omega
    · have := H j hj; rw [suffix_add, suffix_add] at this; omega
  · rintro ⟨k, hk, H⟩
    refine ⟨k, ?_, fun j hj => ?_⟩
    · rw [suffix_add, suffix_add]; omega
    · rw [suffix_add, suffix_add]; have := H j hj; omega

theorem dle_add_iff {a b v : Mono n} :
    dle (fun i => a i + v i) (fun i => b i + v i) ↔ dle a b := by
  unfold dle
  rw [dlt_add_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · refine Or.inr (funext fun i => ?_)
      have := congrFun h i
      omega
  · rintro (h | rfl)
    · exact Or.inl h
    · exact Or.inr rfl

def inLevel (j : ℕ) (m : Mono n) : Prop :=
  ∀ i : Fin n, j ≤ (i : ℕ) → m i = 0

theorem inLevel_mono {j j' : ℕ} (h : j ≤ j') {m : Mono n}
    (hm : inLevel j m) : inLevel j' m :=
  fun i hi => hm i (le_trans h hi)

theorem inLevel_top (m : Mono n) : inLevel n m :=
  fun i hi => absurd i.isLt (not_lt.mpr hi)

theorem dlt_of_inLevel {j : ℕ} {m m' : Mono n} (hdeg : m'.deg = m.deg)
    (hm : inLevel j m) (hm' : ¬ inLevel j m') : dlt m' m := by
  unfold inLevel at hm'
  push Not at hm'
  obtain ⟨i0, hi0j, hi0⟩ := hm'
  have hsne : (univ.filter fun i : Fin n => j ≤ (i : ℕ) ∧ m' i ≠ 0).Nonempty :=
    ⟨i0, by simp [hi0j, hi0]⟩
  set s := univ.filter fun i : Fin n => j ≤ (i : ℕ) ∧ m' i ≠ 0 with hs
  have hKmem : s.max' hsne ∈ s := s.max'_mem hsne
  set K := s.max' hsne with hK
  obtain ⟨hKj, hKpos⟩ : j ≤ (K : ℕ) ∧ m' K ≠ 0 := (mem_filter.mp hKmem).2
  refine (dlt_iff_exists_exp hdeg).mpr ⟨K, ?_, ?_⟩
  · rw [hm K hKj]; omega
  · intro l hl
    have hlj : j ≤ (l : ℕ) := by omega
    rw [hm l hlj]
    by_contra hne
    have hls : l ∈ s := mem_filter.mpr ⟨mem_univ l, hlj, hne⟩
    have := s.le_max' l hls
    rw [← hK] at this
    exact absurd (Fin.le_def.mp this) (by omega)

end Mono

open Mono

noncomputable def slice (n j d : ℕ) : Finset (Mono n) :=
  (degSlice n d).filter (inLevel j)

theorem mem_slice {j d : ℕ} {m : Mono n} :
    m ∈ slice n j d ↔ m.deg = d ∧ inLevel j m := by
  rw [slice, Finset.mem_filter, mem_degSlice]

noncomputable def NN (n j d : ℕ) : ℕ := (slice n j d).card

theorem slice_top (n d : ℕ) : slice n n d = degSlice n d :=
  Finset.filter_true_of_mem fun m _ => inLevel_top m

theorem NN_top (n d : ℕ) : NN n n d = (n + d - 1).choose d := by
  rw [NN, slice_top, card_degSlice]

noncomputable def rankIn (n j d : ℕ) (τ : Mono n) : ℕ :=
  ((slice n j d).filter fun w => dle w τ).card

theorem rank_eq_rankIn (τ : Mono n) : rank τ = rankIn n n τ.deg τ := by
  rw [rank, rankIn, slice_top]

theorem rankIn_mono_ref {n j d : ℕ} {μ τ' : Mono n} (h : dle μ τ') :
    rankIn n j d μ ≤ rankIn n j d τ' :=
  Finset.card_le_card fun w hw => by
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, dle_trans hw.2 h⟩

noncomputable def topSupp (m : Mono n) (hm : ∃ i, 0 < m i) : Fin n :=
  (univ.filter fun i : Fin n => 0 < m i).max'
    (by obtain ⟨i, hi⟩ := hm; exact ⟨i, by simp [hi]⟩)

theorem card_minGen_le (G Sprev : Finset (Mono n))
    (hne : ∀ g ∈ G, ∃ i, 0 < g i)
    (hG : ∀ g (hg : g ∈ G),
      (fun i => if i = topSupp g (hne g hg) then g i - 1 else g i) ∈ Sprev) :
    G.card ≤ Sprev.card * n := by
  classical
  rcases Nat.eq_zero_or_pos n with h0 | hn0
  · have hGempty : G.card = 0 := by
      by_contra hcard
      obtain ⟨g, hg⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard)
      have hne' := hne g hg
      rcases hne' with ⟨i, _hi⟩
      simpa [h0] using i.isLt
    simp [h0, hGempty]
  · have hprod : (Sprev.product (univ : Finset (Fin n))).card = Sprev.card * n := by
      simp
    have hcard : G.card ≤ (Sprev.product (univ : Finset (Fin n))).card := by
      apply Finset.card_le_card_of_injOn
        (f := fun g => if hg : g ∈ G then
          ((fun i => if i = topSupp g (hne g hg) then g i - 1 else g i),
            topSupp g (hne g hg))
          else (g, ⟨0, hn0⟩))
      · intro g hg
        rw [Finset.mem_coe] at hg
        simp only [dif_pos hg]
        exact Finset.mem_product.mpr ⟨hG g hg, mem_univ _⟩
      · intro g₁ h₁ g₂ h₂ heq
        rw [Finset.mem_coe] at h₁ h₂
        simp only [dif_pos h₁, dif_pos h₂, Prod.mk.injEq] at heq
        obtain ⟨hfun, hidx⟩ := heq
        have htop : 0 < g₁ (topSupp g₁ (hne g₁ h₁)) := by
          have := (univ.filter fun i : Fin n => 0 < g₁ i).max'_mem
            (by obtain ⟨i, hi⟩ := hne g₁ h₁; exact ⟨i, by simp [hi]⟩)
          exact (Finset.mem_filter.mp this).2
        have htop2 : 0 < g₂ (topSupp g₂ (hne g₂ h₂)) := by
          have := (univ.filter fun i : Fin n => 0 < g₂ i).max'_mem
            (by obtain ⟨i, hi⟩ := hne g₂ h₂; exact ⟨i, by simp [hi]⟩)
          exact (Finset.mem_filter.mp this).2
        funext i
        have := congrFun hfun i
        by_cases h : i = topSupp g₁ (hne g₁ h₁)
        · subst h
          rw [if_pos rfl, if_pos (by simpa using hidx)] at this
          have htop2' : 0 < g₂ (topSupp g₁ (hne g₁ h₁)) := by simpa [hidx] using htop2
          have hg1 : g₁ (topSupp g₁ (hne g₁ h₁)) = (g₁ (topSupp g₁ (hne g₁ h₁)) - 1) + 1 := by
            omega
          have hg2 : g₂ (topSupp g₁ (hne g₁ h₁)) = (g₂ (topSupp g₁ (hne g₁ h₁)) - 1) + 1 := by
            omega
          omega
        · rw [if_neg h, if_neg (by simpa [hidx] using h)] at this
          exact this
    exact hcard.trans_eq hprod

end F4Support
