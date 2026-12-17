import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace8
import Proofs.NumberField.NumberFieldMvpolyRingHomLt
import Proofs.NumberField.NumberFieldPlaceFinrankLt3

noncomputable section

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_956 NumberField Module

namespace aux_sym_5167.AuxNs5216.AuxNs1885

open aux_sym_5167.AuxNs5216.AuxNs5170 (aux_lem_585 aux_lem_531 aux_lem_319 aux_sym_63 aux_lem_253 ideal_lt_lem
  ideal_le_of_place_lem_3)

inductive AuxNs306 (k K : Type) (p M c s : ℕ) where
  | unit (u : Fin p → K)
  | small (u : Fin p → K) (x : K)
  | eqn (u : Fin p → K) (j : Fin c) (b : Fin (M + 1)) (l : Fin s)
  | const (a : k)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : AuxNs400 k K} (Δ : AuxNs4000 Y) {p : ℕ}
  (D : Fin p → Derivation k K K) (E : Set K) (m : ℕ) (f : Fin (p + 1) → K)

abbrev AuxNs5881 : Type := AuxNs306 k K p Y.M Δ.count Δ.size

def aevalDef_34 (j : Fin Δ.count) (l : Fin Δ.size) : K := aeval Y.x (Δ.eqn j l)

def auxDef_8164 (j : Fin Δ.count) (b : Fin (Y.M + 1)) (l : Fin Δ.size) : K := aevalDef_34 Δ j l / Y.x b ^ Δ.deg j

def aux_decl_310 (u : Fin p → K) (y : K) (i : Fin (p + 1)) : K := (f i / aux_sym_343 D u ^ m) ^ Δ.level / y ^ m

def aux_sym_288 : AuxNs5881 Δ (p := p) → Option (Fin p → K)
  | .unit u => some u
  | .small u _ => some u
  | .eqn u _ _ _ => some u
  | .const _ => none

def AuxNs91 : AuxNs5881 Δ (p := p) → Prop
  | .unit u => aux_sym_343 D u ≠ 0 ∧ ∀ i, u i ∈ E
  | .small u x => aux_sym_343 D u ≠ 0 ∧ (∀ i, u i ∈ E) ∧ x ≠ 0
  | .eqn u j _ l => aux_sym_343 D u ≠ 0 ∧ (∀ i, u i ∈ E) ∧ aevalDef_34 Δ j l ≠ 0
  | .const a => a ≠ 0

open Classical in
def finsetDef_210 : AuxNs5881 Δ (p := p) → Finset K
  | .unit u => Finset.univ.image (aux_decl_310 Δ D m f u 1) ∪ Finset.univ.image u ∪ Finset.univ.image (fun i => (u i)⁻¹)
  | .small u x => Finset.univ.image (aux_decl_310 Δ D m f u (x ^ Δ.level))
  | .eqn u j b l => Finset.univ.image (aux_decl_310 Δ D m f u (auxDef_8164 Δ j b l ^ Δ.weight j)) ∪
      Finset.univ.image (fun i => Y.x i / Y.x b) ∪ Finset.univ.image (fun l' => aevalDef_34 Δ j l' / aevalDef_34 Δ j l)
  | .const _ => ∅

open Classical in
def finsetDef_55 : AuxNs5881 Δ (p := p) → Finset K
  | .unit _ => ∅
  | .small _ x => {x}
  | .eqn _ j b l => {auxDef_8164 Δ j b l}
  | .const a => {algebraMap k K a}

open Classical in
def finsetDef_232 (c : AuxNs5881 Δ (p := p)) : Finset K := if AuxNs91 Δ D E c then finsetDef_210 Δ D m f c else ∅

open Classical in
def auxDef_9224 (c : AuxNs5881 Δ (p := p)) : Finset K := if AuxNs91 Δ D E c then finsetDef_55 Δ c else {1}

theorem aux_ne_zero_lem_325 {c : AuxNs5881 Δ (p := p)} {u : Fin p → K} (hc : AuxNs91 Δ D E c) (hu : aux_sym_288 Δ c = some u) :
    aux_sym_343 D u ≠ 0 ∧ ∀ i, u i ∈ E := by
  cases c <;> simp only [aux_sym_288, Option.some.injEq, reduceCtorEq] at hu <;> subst hu <;>
    simp only [AuxNs91] at hc <;> first | exact hc | exact ⟨hc.1, hc.2.1⟩

theorem aux_eq_lem_13592 {c : AuxNs5881 Δ (p := p)} (hc : aux_sym_288 Δ c = none) : ∃ a, c = .const a := by
  cases c <;> simp only [aux_sym_288, reduceCtorEq] at hc
  exact ⟨_, rfl⟩

private theorem aux_mem_lem_22 {O : ValuationSubring K} {a : K} {e : ℕ} (he : 0 < e) (h : a ^ e ∈ O) : a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff he.ne').mp h

private theorem aux_mem_lem_798 {O : ValuationSubring K} {a y : K} {e n : ℕ} (he : 0 < e) (hy : y ∈ O)
    (hy0 : y ≠ 0) (h : a ^ e / y ^ n ∈ O) : a ∈ O := by
  refine aux_mem_lem_22 he ?_
  rw [← div_mul_cancel₀ (a ^ e) (pow_ne_zero n hy0)]
  exact mul_mem h (pow_mem hy n)

theorem aux_mem_lem_2310 {O : ValuationSubring K} {c : AuxNs5881 Δ (p := p)} {u : Fin p → K} (hc : AuxNs91 Δ D E c)
    (hu : aux_sym_288 Δ c = some u) (hA : ∀ a ∈ finsetDef_232 Δ D E m f c, a ∈ O) (hB : ∀ b ∈ auxDef_9224 Δ D E c, O.valuation b < 1)
    (i : Fin (p + 1)) : f i / aux_sym_343 D u ^ m ∈ O := by
  have hA' : ∀ a ∈ finsetDef_210 Δ D m f c, a ∈ O := by simpa only [finsetDef_232, hc, ↓reduceIte] using hA
  have hB' : ∀ b ∈ finsetDef_55 Δ c, O.valuation b < 1 := by simpa only [auxDef_9224, hc, ↓reduceIte] using hB
  cases c with
  | unit u' =>
    simp only [aux_sym_288, Option.some.injEq] at hu
    subst hu
    have hq := hA' (aux_decl_310 Δ D m f u' 1 i) (by simp [finsetDef_210])
    exact aux_mem_lem_798 Δ.aux_sym_1705 (one_mem O) one_ne_zero hq
  | small u' x =>
    simp only [aux_sym_288, Option.some.injEq] at hu
    subst hu
    have hx0 : x ≠ 0 := hc.2.2
    have hx : x ∈ O := (O.valuation_le_one_iff x).mp (hB' x (by simp [finsetDef_55])).le
    have hq := hA' (aux_decl_310 Δ D m f u' (x ^ Δ.level) i) (by simp [finsetDef_210])
    exact aux_mem_lem_798 Δ.aux_sym_1705 (pow_mem hx _) (pow_ne_zero _ hx0) hq
  | eqn u' j b l =>
    simp only [aux_sym_288, Option.some.injEq] at hu
    subst hu
    have he0 : auxDef_8164 Δ j b l ≠ 0 := div_ne_zero hc.2.2 (pow_ne_zero _ (Y.x_ne b))
    have he : auxDef_8164 Δ j b l ∈ O := (O.valuation_le_one_iff _).mp (hB' _ (by simp [finsetDef_55])).le
    have hq := hA' (aux_decl_310 Δ D m f u' (auxDef_8164 Δ j b l ^ Δ.weight j) i) (by simp [finsetDef_210])
    exact aux_mem_lem_798 Δ.aux_sym_1705 (pow_mem he _) (pow_ne_zero _ he0) hq
  | const a => simp [aux_sym_288] at hu

theorem of_alg_hom_lem_12 {O : ValuationSubring K} (hk : ∀ a : k, algebraMap k K a ∈ O) {c : AuxNs5881 Δ (p := p)}
    (hc : AuxNs91 Δ D E c) (hB : ∀ b ∈ auxDef_9224 Δ D E c, O.valuation b < 1) : (aux_sym_288 Δ c).isSome := by
  cases c with
  | const a =>
    exfalso
    have ha : a ≠ 0 := hc
    have hlt : O.valuation (algebraMap k K a) < 1 := hB _ (by simp [auxDef_9224, hc, finsetDef_55])
    have hinv : O.valuation (algebraMap k K a)⁻¹ ≤ 1 := by
      rw [← map_inv₀]
      exact (O.valuation_le_one_iff _).mpr (hk a⁻¹)
    have h1 := (O.valuation.one_lt_val_iff (inv_ne_zero ((map_ne_zero (algebraMap k K)).mpr ha))).mpr
      (by rwa [inv_inv])
    exact (not_lt.mpr hinv) h1
  | _ => rfl

theorem aux_lem_21353 (h_step_30675 : ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ (u : Fin p → K) (y : K),
      (∀ i, u i ∈ E) ∧ aux_sym_343 D u ≠ 0 ∧ y ≠ 0 ∧ (∀ i, (f i / aux_sym_343 D u ^ m) ^ Δ.level / y ^ m ∈ O) ∧
      (((∀ i, O.valuation (u i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧ (y = x ^ Δ.level ∨ ∃ j, Δ.aux_decl_540 O j x ∧ y = x ^ Δ.weight j)))
    (O : ValuationSubring K) : ∃ c : AuxNs5881 Δ (p := p), AuxNs91 Δ D E c ∧ (∀ a ∈ finsetDef_232 Δ D E m f c, a ∈ O) ∧
      ∀ b ∈ auxDef_9224 Δ D E c, O.valuation b < 1 := by
  classical
  by_cases hk : ∀ a : k, algebraMap k K a ∈ O
  swap
  · obtain ⟨a, ha⟩ := not_forall.mp hk
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact ha (by rw [map_zero]; exact zero_mem O)
    have hgt : 1 < O.valuation (algebraMap k K a) := not_le.mp fun h => ha ((O.valuation_le_one_iff _).mp h)
    have hlt : O.valuation (algebraMap k K a⁻¹) < 1 := by
      rw [map_inv₀]
      exact (O.valuation.one_lt_val_iff ((map_ne_zero (algebraMap k K)).mpr ha0)).mp hgt
    have hV : AuxNs91 Δ D E (.const a⁻¹ : AuxNs5881 Δ (p := p)) := inv_ne_zero ha0
    refine ⟨.const a⁻¹, hV, ?_, ?_⟩
    · simp [finsetDef_232, hV, finsetDef_210]
    · simpa [auxDef_9224, hV, finsetDef_55] using hlt
  obtain ⟨u, y, hE, aux_sym_5952, hy0, hq, h_step_49023⟩ := h_step_30675 O hk
  rcases h_step_49023 with ⟨hu, rfl⟩ | ⟨x, hx, rfl | ⟨j, ⟨b, l, hb, aux_sym_6589, hmax⟩, rfl⟩⟩
  · have hV : AuxNs91 Δ D E (.unit u : AuxNs5881 Δ (p := p)) := ⟨aux_sym_5952, hE⟩
    refine ⟨.unit u, hV, ?_, ?_⟩
    · simp only [finsetDef_232, hV, ↓reduceIte, finsetDef_210, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact hq i
      · exact (O.valuation_le_one_iff _).mp (hu i).le
      · exact (O.valuation_le_one_iff _).mp (by rw [map_inv₀, hu i, inv_one])
    · simp [auxDef_9224, hV, finsetDef_55]
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow Δ.aux_sym_1705.ne')
    have hV : AuxNs91 Δ D E (.small u x : AuxNs5881 Δ (p := p)) := ⟨aux_sym_5952, hE, hx0⟩
    refine ⟨.small u x, hV, ?_, ?_⟩
    · simp only [finsetDef_232, hV, ↓reduceIte, finsetDef_210, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ⟨i, rfl⟩
      exact hq i
    · simpa [auxDef_9224, hV, finsetDef_55] using hx
  · have hv' : O.valuation x = O.valuation (auxDef_8164 Δ j b l) := aux_sym_6589
    have h_step_4308 : aevalDef_34 Δ j l ≠ 0 := by
      intro h_step_4308
      obtain ⟨l', hl'⟩ := Δ.proper j
      have h0 := hmax l'
      rw [show aeval Y.x (Δ.eqn j l) = 0 from h_step_4308, map_zero, le_zero_iff, Valuation.zero_iff] at h0
      exact hl' h0
    have hV : AuxNs91 Δ D E (.eqn u j b l : AuxNs5881 Δ (p := p)) := ⟨aux_sym_5952, hE, h_step_4308⟩
    refine ⟨.eqn u j b l, hV, ?_, ?_⟩
    · simp only [finsetDef_232, hV, ↓reduceIte, finsetDef_210, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨l', rfl⟩)
      · refine (O.valuation_le_one_iff _).mp ?_
        have h := (O.valuation_le_one_iff _).mpr (hq i)
        simpa only [aux_decl_310, map_div₀, map_pow, hv'] using h
      · exact hb i
      · refine (O.valuation_le_one_iff _).mp ?_
        rw [map_div₀]
        exact div_le_one_of_le₀ (hmax l') zero_le
    · simp only [auxDef_9224, hV, ↓reduceIte, finsetDef_55, Finset.mem_singleton, forall_eq]
      rw [← hv']
      exact hx

private theorem log_i_sup_le_lem {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {q L : ℕ}
    (g : Fin (q + 1) → F) (hL : L ≠ 0) (hg : g 0 ≠ 0) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, w (g i) ^ L ≤ B ^ L) :
    Real.log (⨆ i, w (g i)) ≤ Real.log B := by
  have hle : ∀ i, w (g i) ≤ B := fun i => (pow_le_pow_iff_left₀ (apply_nonneg w _) hB hL).1 (h i)
  have hpos : 0 < ⨆ i, w (g i) :=
    (FinitePlace.pos_iff.2 hg).trans_le (le_ciSup (f := fun i => w (g i)) (Set.finite_range _).bddAbove 0)
  exact Real.log_le_log hpos (ciSup_le hle)

private theorem le_of_number_field_place_lem_22 {F : Type} [Field F] [NumberField F] (z : AuxStruct13 K F) (w : FinitePlace F)
    (u : Fin p → K) (y : K) (i : Fin (p + 1)) (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hq : aux_decl_310 Δ D m f u y i ∈ z.A) (aux_sym_1386 : w (z.val (aux_decl_310 Δ D m f u y i)) ≤ 1) (hfi : f i ∈ z.A)
    (aux_sym_5952 : aux_sym_343 D u ∈ z.A) (h_step_35628 : aux_sym_343 D u ≠ 0) :
    w (z.val (f i)) ^ Δ.level ≤ w (z.val (aux_sym_343 D u)) ^ (m * Δ.level) * w (z.val y) ^ m := by
  have key : f i ^ Δ.level = aux_decl_310 Δ D m f u y i * y ^ m * aux_sym_343 D u ^ (m * Δ.level) := by
    simp only [aux_decl_310, div_pow, ← pow_mul]
    field_simp
  rw [← map_pow, ← aux_lem_531 z hfi, key, aux_lem_585 z (mul_mem hq (pow_mem hy m)) (pow_mem aux_sym_5952 _),
    aux_lem_585 z hq (pow_mem hy m), aux_lem_531 z hy, aux_lem_531 z aux_sym_5952, map_mul, map_mul, map_pow, map_pow]
  have h0 : 0 ≤ w (z.val y) ^ m * w (z.val (aux_sym_343 D u)) ^ (m * Δ.level) :=
    mul_nonneg (pow_nonneg (apply_nonneg w _) _) (pow_nonneg (apply_nonneg w _) _)
  calc _ = w (z.val (aux_decl_310 Δ D m f u y i)) * (w (z.val y) ^ m * w (z.val (aux_sym_343 D u)) ^ (m * Δ.level)) := by
        ring
    _ ≤ 1 * (w (z.val y) ^ m * w (z.val (aux_sym_343 D u)) ^ (m * Δ.level)) := mul_le_mul_of_nonneg_right aux_sym_1386 h0
    _ = _ := by ring

open Classical in
theorem aux_lem_5742 {F : Type} [Field F] [NumberField F] (z : AuxStruct13 K F) (w : FinitePlace F)
    (c : AuxNs5881 Δ (p := p)) (u : Fin p → K) (hc : AuxNs91 Δ D E c) (hu : aux_sym_288 Δ c = some u)
    (hA : ∀ a ∈ finsetDef_232 Δ D E m f c, a ∈ z.A ∧ w (z.val a) ≤ 1)
    (hB : ∀ b ∈ auxDef_9224 Δ D E c, b ∈ z.A ∧ w (z.val b) < 1) (hf : ∀ i, f i ∈ z.A) (aux_sym_706 : z.val (f 0) ≠ 0)
    (aux_sym_5952 : aux_sym_343 D u ∈ z.A) (hJ' : (aux_sym_343 D u)⁻¹ ∈ z.A) (hu' : ∀ i, u i ∈ z.A ∧ (u i)⁻¹ ∈ z.A)
    (h_step_52168 : Δ.AuxNs168 z w) :
    Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (aux_sym_343 D u))) -
        if ∃ i, w (z.val (u i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := ideal_lt_lem w
  have h_step_33088 : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := Real.log_pos hN1
  have h_step_7190 : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := inv_pos.2 (zero_lt_one.trans hN1)
  have h_step_35628 : aux_sym_343 D u ≠ 0 := (aux_ne_zero_lem_325 Δ D E hc hu).1
  have h_step_54908 : 0 < w (z.val (aux_sym_343 D u)) := FinitePlace.pos_iff.2 (aux_lem_253 z aux_sym_5952 hJ' h_step_35628)
  have hL : Δ.level ≠ 0 := Δ.aux_sym_1705.ne'
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_step_7639 : (∀ i, w (z.val (f i)) ^ Δ.level ≤
      (w (z.val (aux_sym_343 D u)) ^ m * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level) →
      Real.log (⨆ i, w (z.val (f i))) ≤ m * (Real.log (w (z.val (aux_sym_343 D u))) -
        if ∃ i, w (z.val (u i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro h
    have hS := log_i_sup_le_lem w (fun i => z.val (f i)) hL aux_sym_706 (mul_pos (pow_pos h_step_54908 m) (pow_pos h_step_7190 m)).le h
    rw [Real.log_mul (pow_pos h_step_54908 m).ne' (pow_pos h_step_7190 m).ne', Real.log_pow, Real.log_pow, Real.log_inv] at hS
    split_ifs <;> nlinarith
  have hA' : ∀ a ∈ finsetDef_210 Δ D m f c, a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
    hA a (by simpa only [finsetDef_232, hc, ↓reduceIte] using ha)
  have hB' : ∀ b ∈ finsetDef_55 Δ c, b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
    hB b (by simpa only [auxDef_9224, hc, ↓reduceIte] using hb)
  cases c with
  | const a => simp [aux_sym_288] at hu
  | unit u' =>
    simp only [aux_sym_288, Option.some.injEq] at hu
    subst hu
    have hu0 : ∀ i, u' i ≠ 0 := by
      intro i h0
      apply h_step_35628
      unfold aux_sym_343
      exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]
    have hw1 : ∀ i, w (z.val (u' i)) = 1 := by
      intro i
      obtain ⟨ha, aux_sym_4153⟩ := hA' (u' i) (by simp [finsetDef_210])
      obtain ⟨hb, hb1⟩ := hA' (u' i)⁻¹ (by simp [finsetDef_210])
      have aux_sym_8036 : z.val (u' i) ≠ 0 := aux_lem_253 z ha hb (hu0 i)
      rw [aux_sym_63 z ha hb, map_inv₀, inv_le_one₀ (FinitePlace.pos_iff.2 aux_sym_8036)] at hb1
      exact le_antisymm aux_sym_4153 hb1
    have hno : ¬ ∃ i, w (z.val (u' i)) ≠ 1 := not_exists.2 fun i h => h (hw1 i)
    have hS := log_i_sup_le_lem w (fun i => z.val (f i)) hL aux_sym_706 (pow_pos h_step_54908 m).le fun i => by
      have hq := hA' (aux_decl_310 Δ D m f u' 1 i) (by simp [finsetDef_210])
      refine (le_of_number_field_place_lem_22 Δ D m f z w u' 1 i (one_mem _) one_ne_zero hq.1 hq.2 (hf i) aux_sym_5952 h_step_35628).trans ?_
      rw [aux_lem_319, map_one, one_pow, mul_one, pow_mul]
    rw [Real.log_pow] at hS
    simp only [hno, ↓reduceIte, sub_zero]
    exact hS
  | small u' x =>
    simp only [aux_sym_288, Option.some.injEq] at hu
    subst hu
    obtain ⟨hxA, hx1⟩ := hB' x (by simp [finsetDef_55])
    have h_step_55359 := ideal_le_of_place_lem_3 w hx1
    refine h_step_7639 fun i => ?_
    have hq := hA' (aux_decl_310 Δ D m f u' (x ^ Δ.level) i) (by simp [finsetDef_210])
    refine (le_of_number_field_place_lem_22 Δ D m f z w u' (x ^ Δ.level) i (pow_mem hxA _) (pow_ne_zero _ hc.2.2) hq.1 hq.2 (hf i)
      aux_sym_5952 h_step_35628).trans ?_
    have hxp : (w (z.val x) ^ Δ.level) ^ m ≤ ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level := by
      rw [← pow_mul, ← pow_mul, mul_comm]
      exact pow_le_pow_left₀ (apply_nonneg w _) h_step_55359 _
    rw [aux_lem_531 z hxA, map_pow, pow_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left hxp (pow_nonneg (pow_nonneg h_step_54908.le _) _)
  | eqn u' j b l =>
    simp only [aux_sym_288, Option.some.injEq] at hu
    subst hu
    obtain ⟨-, -, h_step_38068⟩ := hc
    have he0 : auxDef_8164 Δ j b l ≠ 0 := div_ne_zero h_step_38068 (pow_ne_zero _ (Y.x_ne b))
    obtain ⟨h_step_39651, he1⟩ := hB' (auxDef_8164 Δ j b l) (by simp [finsetDef_55])
    have hg := h_step_52168 j b l h_step_38068 (fun i => hA' (Y.x i / Y.x b) (by simp [finsetDef_210]))
      (fun l' => hA' (aevalDef_34 Δ j l' / aevalDef_34 Δ j l) (by simp [finsetDef_210])) h_step_39651 he1
    have hg' : w (z.val (auxDef_8164 Δ j b l)) ^ Δ.weight j ≤
        ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level := by
      rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos (zero_lt_one.trans hN1) _)]
      exact hg
    refine h_step_7639 fun i => ?_
    have hq := hA' (aux_decl_310 Δ D m f u' (auxDef_8164 Δ j b l ^ Δ.weight j) i) (by simp [finsetDef_210])
    have h := le_of_number_field_place_lem_22 Δ D m f z w u' (auxDef_8164 Δ j b l ^ Δ.weight j) i (pow_mem h_step_39651 _)
      (pow_ne_zero _ he0) hq.1 hq.2 (hf i) aux_sym_5952 h_step_35628
    rw [aux_lem_531 z h_step_39651, map_pow] at h
    calc _ ≤ w (z.val (aux_sym_343 D u')) ^ (m * Δ.level) * (w (z.val (auxDef_8164 Δ j b l)) ^ Δ.weight j) ^ m := h
      _ ≤ w (z.val (aux_sym_343 D u')) ^ (m * Δ.level) *
            (((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (apply_nonneg w _) _) hg' m)
            (pow_nonneg h_step_54908.le _)
      _ = _ := by ring

end aux_sym_5167.AuxNs5216.AuxNs1885
