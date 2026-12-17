import Proofs.Derivation.DerivationMvpolyMatrix76

noncomputable section

namespace aux_sym_5167.AuxNs5782

open MvPolynomial Module V.aux_sym_956

namespace AuxNs1295

variable {K : Type} [Field K] [CharZero K] {n m : ℕ}

def aux_sym_198 {t : ℕ} (c : Fin t → K) (z : Fin t → Fin m → Fin n → K) : PluriFormInternal ℚ K n m :=
  ∑ a, c a • (PiTensorProduct.tprod K fun e => wedgeD_2 ℚ n (z a e) : PluriFormInternal ℚ K n m)

theorem sum_eq_of_derivation_lem_30 (δ : Basis (Fin n) K (Derivation ℚ K K)) (ev : PluriFormInternal ℚ K n m →ₗ[K] K)
    (aux_sym_398 : ∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => wedgeD_2 ℚ n (z e)) =
      ∏ e, (Matrix.of fun i j => δ j (z e i)).det)
    {t : ℕ} (c : Fin t → K) (z : Fin t → Fin m → Fin n → K) :
    ev (aux_sym_198 c z) = ∑ a, c a * ∏ e, aux_sym_343 δ (z a e) := by
  simp [aux_sym_198, map_sum, map_smul, aux_sym_398, aux_sym_343]

theorem aux_lem_1574 (δ : Basis (Fin n) K (Derivation ℚ K K)) (O : ValuationSubring K) {y : K}
    (h : y ∈ Submodule.span O {w | ∃ z : Fin m → Fin n → O, w = ∏ e, aux_sym_343 δ fun a => z e a}) :
    ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ O) ∧
      (∀ a e i, z a e i ∈ O) ∧ y = ∑ a, c a * ∏ e, aux_sym_343 δ (z a e) := by
  obtain ⟨t, c, g, hg⟩ := Submodule.mem_span_set'.1 h
  choose aux_sym_5578 h_step_45611 using fun a => (g a).2
  refine ⟨t, fun a => c a, fun a e i => aux_sym_5578 a e i, fun a => (c a).2, fun a e i => (aux_sym_5578 a e i).2, ?_⟩
  rw [← hg]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h_step_45611 a, Algebra.smul_def]
  rfl

open Classical in
def aux_sym_313 {N : ℕ} (η : Fin N → K) : Fin (N + 1) → K := Fin.cons 1 fun i => if η i = 0 then 1 else η i

omit [CharZero K] in
theorem aux_ne_zero_lem_502 {N : ℕ} (η : Fin N → K) (b : Fin (N + 1)) : aux_sym_313 η b ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) b
  · simp [aux_sym_313]
  · by_cases h : η i = 0 <;> simp [aux_sym_313, h]

theorem intermediate_field_mem_lem_2 {N : ℕ} (η : Fin N → K) (i : Fin N) :
    η i ∈ IntermediateField.adjoin ℚ (Set.range (aux_sym_313 η)) := by
  by_cases h : η i = 0
  · rw [h]
    exact zero_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, by simp [aux_sym_313, h]⟩

def auxDef_417 {N : ℕ} (η : Fin N → K) (hη : IntermediateField.adjoin ℚ (Set.range η) = ⊤) :
    AuxNs400 ℚ K where
  M := N
  x := aux_sym_313 η
  x_zero := by simp [aux_sym_313]
  x_ne := aux_ne_zero_lem_502 η
  intermediate_field_fld_3 := by
    rw [eq_top_iff, ← hη, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact intermediate_field_mem_lem_2 η i

theorem aux_lem_11871 (aux_sym_398 : numberFieldDerivationMatrixDef_2) (δ : Basis (Fin n) K (Derivation ℚ K K))
    (f : Fin (n + 1) → K) (hreg : ∀ i (O : ValuationSubring K), (∀ q : ℚ, (q : K) ∈ O) →
      f i ∈ Submodule.span O {w | ∃ z : Fin m → Fin n → O, w = ∏ e, aux_sym_343 δ fun a => z e a}) :
    ∃ (ev : PluriFormInternal ℚ K n m →ₗ[K] K) (ω : Fin (n + 1) → PluriFormInternal ℚ K n m),
      (∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => wedgeD_2 ℚ n (z e)) =
        ∏ e, (Matrix.of fun i j => δ j (z e i)).det) ∧ (∀ i, ev (ω i) = f i) ∧
      ∀ i (O : ValuationSubring K), (∀ a : ℚ, algebraMap ℚ K a ∈ O) →
        auxDef_11757 ℚ n m (O : Set K) (ω i) := by
  choose t c z hc hz hf using fun i => aux_lem_1574 δ ⊤ (hreg i ⊤ fun _ => trivial)
  obtain ⟨ev, hinj, h_step_37519⟩ := aux_sym_398 ℚ K n m δ
  have hω : ∀ i, ev (aux_sym_198 (c i) (z i)) = f i := fun i => (sum_eq_of_derivation_lem_30 δ ev h_step_37519 _ _).trans (hf i).symm
  refine ⟨ev, fun i => aux_sym_198 (c i) (z i), h_step_37519, hω, fun i O hO => ?_⟩
  obtain ⟨t', c', z', hc', hz', hf'⟩ :=
    aux_lem_1574 δ O (hreg i O fun q => by simpa using hO q)
  exact ⟨t', c', z', hc', hz', hinj ((hω i).trans (hf'.trans (sum_eq_of_derivation_lem_30 δ ev h_step_37519 c' z').symm))⟩

omit [CharZero K] in
theorem aux_ne_zero_lem_142 {N M : ℕ} (y : Fin (M + 1) → K) (hy : ∀ b, y b ≠ 0)
    (η : Fin N → K) : ∃ (M' : ℕ) (x : Fin (M' + 1) → K) (e : Fin (M + 1) × Fin (N + 1) → Fin (M' + 1)),
      Function.Surjective e ∧ e (0, 0) = 0 ∧ (∀ b, x b ≠ 0) ∧
        ∀ a d, x (e (a, d)) = y a * aux_sym_313 η d := by
  have hcard : (M + 1) * (N + 1) = M * (N + 1) + N + 1 := by ring
  let e : Fin (M + 1) × Fin (N + 1) ≃ Fin (M * (N + 1) + N + 1) :=
    finProdFinEquiv.trans (finCongr hcard)
  refine ⟨M * (N + 1) + N, fun j => y (e.symm j).1 * aux_sym_313 η (e.symm j).2, e, e.surjective,
    Fin.ext ?_, fun b => mul_ne_zero (hy _) (aux_ne_zero_lem_502 η _), fun a d => ?_⟩
  · simp [e]
  · simp

theorem sum_prod_eq_of_derivation_lem_2 (δ : Basis (Fin n) K (Derivation ℚ K K)) (ev : PluriFormInternal ℚ K n m →ₗ[K] K)
    (h_step_37519 : ∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => wedgeD_2 ℚ n (z e)) =
      ∏ e, (Matrix.of fun i j => δ j (z e i)).det) {S : Set K} {ω : PluriFormInternal ℚ K n m}
    (h : auxDef_11757 ℚ n m S ω) : ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K),
      (∀ a, c a ∈ S) ∧ (∀ a e i, z a e i ∈ S) ∧ ev ω = ∑ a, c a * ∏ e, aux_sym_343 δ (z a e) := by
  obtain ⟨t, c, z, hc, hz, hω⟩ := h
  exact ⟨t, c, z, hc, hz, (congrArg ev hω).trans (sum_eq_of_derivation_lem_30 δ ev h_step_37519 c z)⟩

def aux_decl_953 {A B : Subalgebra ℚ K} (hle : A ≤ B) (q : PrimeSpectrum B) : PrimeSpectrum A :=
  ⟨q.asIdeal.comap (Subalgebra.inclusion hle), inferInstance⟩

theorem of_subalgebra_lem_41 (Y : AuxNs400 ℚ K) (b₁ : Fin (Y.M + 1)) {B : Subalgebra ℚ K}
    (hle : Y.aux_sym_7565 b₁ ≤ B) (q : PrimeSpectrum B) {y : K}
    (hy : y ∈ Y.aux_sym_5398 b₁ (aux_decl_953 hle q)) : AuxNs245 B q y := by
  obtain ⟨s, hs, hsy⟩ := hy
  exact ⟨Subalgebra.inclusion hle s, hs, hle hsy⟩

theorem submodule_prod_mem_of_derivation_lem (δ : Basis (Fin n) K (Derivation ℚ K K)) (ev : PluriFormInternal ℚ K n m →ₗ[K] K)
    (h_step_37519 : ∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => wedgeD_2 ℚ n (z e)) =
      ∏ e, (Matrix.of fun i j => δ j (z e i)).det) (Y : AuxNs400 ℚ K) (ω : PluriFormInternal ℚ K n m)
    (hY : ∀ b (q : PrimeSpectrum (Y.aux_sym_7565 b)), auxDef_11757 ℚ n m (Y.aux_sym_5398 b q) ω)
    {M : ℕ} (x : Fin (M + 1) → K) (b : Fin (M + 1)) (b₁ : Fin (Y.M + 1))
    (hle : Y.aux_sym_7565 b₁ ≤ Algebra.adjoin ℚ (Set.range fun j => x j / x b)) :
    ev ω ∈ Submodule.span (Algebra.adjoin ℚ (Set.range fun j => x j / x b))
      (Set.range fun I : Fin m → Fin n → Fin (M + 1) => ∏ e, aux_sym_343 δ fun a => x (I e a) / x b) := by
  refine mem_of_submodule_lem_97 _ _ fun q' => ?_
  obtain ⟨t', c', z', hc', hz', h_step_22505⟩ := sum_prod_eq_of_derivation_lem_2 δ ev h_step_37519 (hY b₁ (aux_decl_953 hle q'))
  rw [h_step_22505]
  exact submodule_sum_of_derivation_lem δ (fun j => x j / x b) q' c' z'
    (fun a => of_subalgebra_lem_41 Y b₁ hle q' (hc' a))
    fun a e' j => of_subalgebra_lem_41 Y b₁ hle q' (hz' a e' j)

end AuxNs1295

open AuxNs1295 in
theorem aux_lem_12897 : AuxNs1295 := by
  intro aux_sym_398 aux_sym_3024 K _ _ n N δ η hn hη hgen
  obtain ⟨m, f, hind, hreg⟩ := hgen n δ hn
  obtain ⟨ev, ω, h_step_37519, hω, aux_sym_1515⟩ := aux_lem_11871 aux_sym_398 δ f hreg
  obtain ⟨Y, hY⟩ := aux_sym_3024 ℚ K n m (n + 1) ω ⟨auxDef_417 η hη⟩ aux_sym_1515
  obtain ⟨M, x, e, he, he0, h_step_16173, hx⟩ := aux_ne_zero_lem_142 Y.x Y.x_ne η
  refine ⟨M, m, x, f, ?_, h_step_16173, fun i => ?_, hind, fun i b => ?_⟩
  · rw [← he0, hx, Y.x_zero]
    simp [aux_sym_313]
  · by_cases h : η i = 0
    · exact Or.inl h
    · refine Or.inr ⟨e (0, i.succ), ?_⟩
      rw [hx, Y.x_zero]
      simp [aux_sym_313, h]
  · obtain ⟨⟨b₁, d₁⟩, rfl⟩ := he b
    rw [← hω i]
    refine submodule_prod_mem_of_derivation_lem δ ev h_step_37519 Y (ω i) (hY i) x _ b₁ (Algebra.adjoin_le ?_)
    rintro _ ⟨a, rfl⟩
    refine Algebra.subset_adjoin ⟨e (a, d₁), ?_⟩
    show x (e (a, d₁)) / x (e (b₁, d₁)) = Y.x a / Y.x b₁
    rw [hx, hx]
    exact mul_div_mul_right _ _ (aux_ne_zero_lem_502 η d₁)

end aux_sym_5167.AuxNs5782
