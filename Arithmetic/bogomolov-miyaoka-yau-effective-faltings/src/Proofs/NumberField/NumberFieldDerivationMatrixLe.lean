import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation6
import Proofs.Scheme.SchemeSheafNumberField2
import Proofs.NumberField.NumberFieldDerivationKaehlerEq
import Proofs.Derivation.DerivationMatrixDetEq

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs416.AuxNs6660 aux_sym_5167.V.aux_sym_956 AuxNs4790

namespace AuxNs6604

private theorem aux_le_lem_8134 {K : Type} [Field K] (O : ValuationSubring K) {c : K}
    (hc : c ∈ O) (hc0 : c ≠ 0) : 1 ≤ O.valuation c⁻¹ := by
  have h1 : O.valuation c ≤ 1 := (O.valuation_le_one_iff c).2 hc
  calc (1 : _) = O.valuation c⁻¹ * O.valuation c := by
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
    _ ≤ O.valuation c⁻¹ := mul_le_of_le_one_right' h1

private theorem aux_ne_zero_lem_254 {K : Type} [Field K] {κ φ c J : K} (hκ : κ ≠ 0) (hφ : φ ≠ 0)
    (h : κ⁻¹ * φ = c * J) : c ≠ 0 ∧ κ / φ * J = c⁻¹ := by
  have h_step_15598 : c * J ≠ 0 := h ▸ mul_ne_zero (inv_ne_zero hκ) hφ
  have hc0 : c ≠ 0 := left_ne_zero_of_mul h_step_15598
  refine ⟨hc0, ?_⟩
  have hφ' : φ = κ * (c * J) := by rw [← h, ← mul_assoc, mul_inv_cancel₀ hκ, one_mul]
  rw [hφ']
  field_simp [right_ne_zero_of_mul h_step_15598]

private theorem aux_ne_zero_lem_90 {k : Type} [Field k] {V : AuxNs4790 k} {D : V.AuxNs84}
    {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1) (hf : D.auxDef_9563 U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

private theorem sum_eq_lem_245 {K : Type} [Field K] [CharZero K] {n : ℕ} (c : Fin n → K)
    (e : Fin n → Derivation ℚ K K) (x : K) : (∑ j, c j • e j) x = ∑ j, c j * e j x := by
  change ((∑ j, c j • e j : Derivation ℚ K K) : K →ₗ[ℚ] K) x = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

private theorem eq_of_derivation_lem_461 {K : Type} [Field K] [CharZero K] {n : ℕ}
    (aux_sym_1508 : Module.Basis (Fin n) K (Derivation ℚ K K)) (d : Fin n → Derivation ℚ K K)
    {y : Fin n → K} (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) (l : Fin n) :
    aux_decl_625 (fun j => aux_sym_1508 j) y l = d l := by
  let C : Matrix (Fin n) (Fin n) K := Matrix.of fun l j => aux_sym_1508.repr (d l) j
  have hsum : ∀ l, d l = ∑ j, C l j • aux_sym_1508 j := fun l => (aux_sym_1508.sum_repr (d l)).symm
  have h_step_35176 : C * Matrix.of (fun a i => aux_sym_1508 a (y i)) = 1 := by
    ext l i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := hd i l
    rw [hsum l, sum_eq_lem_245] at h
    simp only [Matrix.of_apply]
    rw [h]
    by_cases aux_sym_5033 : i = l
    · subst aux_sym_5033; simp
    · simp [aux_sym_5033, Ne.symm aux_sym_5033]
  have hinv : (Matrix.of fun a i => aux_sym_1508 a (y i))⁻¹ = C := Matrix.inv_eq_left_inv h_step_35176
  unfold aux_decl_625
  rw [hinv, hsum l]

private theorem eq_of_derivation_list_lem_13 {S S' K : Type} [CommRing S] [CommRing S'] [Field K] [Algebra S K]
    [Algebra S' K] {n : ℕ} {δ : Fin n → Derivation S K K} {δ' : Fin n → Derivation S' K K}
    (h : ∀ l x, δ l x = δ' l x) (L : List (Fin n)) (x : K) :
    listDef_78 δ L x = listDef_78 δ' L x := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change δ a (listDef_78 δ L x) = δ' a (listDef_78 δ' L x)
    rw [ih, h]

private theorem eq_of_derivation_lem_439 {K : Type} [Field K] [CharZero K] {n : ℕ} (δ : Fin n → Derivation ℚ K K)
    (u : Fin n → K) : aux_sym_7846 δ u = aux_sym_211 δ u / ∏ i, u i := by
  rw [← matrix_det_eq_of_derivation_lem_15, ← Matrix.det_transpose]
  rfl

private theorem aux_lem_7012 (hC : AuxNs3617) {k : Type} [Field k] [NumberField k]
    {V : AuxNs4790 k} {q s : ℕ} (𝒜 : V.AuxStruct20 q s) (O : ValuationSubring V.K)
    (hO : ∀ c : ℚ, (c : V.K) ∈ O) : ∃ i, AuxNs711 O (𝒜.t i) := by
  have hk : ∀ c : k, algebraMap k V.K c ∈ O := fun c =>
    AuxNs711.aux_mem_lem_2063 (t := (Empty.elim : Empty → V.K)) ⟨hO, fun j => j.elim⟩
      (Subalgebra.algebraMap_mem _ c)
  obtain ⟨x, hx⟩ := hC k V O hk
  obtain ⟨i, hi⟩ := 𝒜.covers x
  exact ⟨i, hO, fun j => hx _ ((𝒜.aux_sym_9165 i (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hi)⟩

private theorem aux_mem_lem_1848 {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k} {q s : ℕ}
    (𝒜 : V.AuxStruct20 q s) {i : Fin (q + 1)} {A : V.AuxNs84} {m : ℕ} {f σ : V.K}
    (hf : A.auxDef_9563 (𝒜.U i) f) (hσ : A.AuxNs6166 m σ) (O : ValuationSubring V.K)
    (hO : AuxNs711 O (𝒜.t i)) : σ * f ^ m ∈ O := by
  refine hO.aux_mem_lem_2063 (((𝒜.aux_sym_9165 i) _).1 fun x hx => ?_)
  have hx0 : A.eqn x ≠ 0 := A.aux_ne_zero_lem_859 x
  have hsplit : σ * f ^ m = σ * A.eqn x ^ m * (f / A.eqn x) ^ m := by
    rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero m hx0)]
  rw [hsplit]
  exact (aux_sym_5398 x).mul_mem (hσ x) ((aux_sym_5398 x).pow_mem (hf x hx).2.1 m)

end AuxNs6604

open AuxNs6604 in
theorem aux_sym_6843 : AuxNs6604 := by
  intro hC h_step_11496 hFE hCF hDF k _ _ V q s 𝒜 aux_sym_1508 aux_sym_2511
  refine ⟨aux_lem_7012 hC 𝒜, fun i hU => ⟨fun K φ κ hK hκ => ?_,
    fun A m f σ hf hσ O hO => aux_mem_lem_1848 𝒜 hf hσ O hO⟩⟩
  have h_step_18868 : κ ≠ 0 := aux_ne_zero_lem_90 hU hκ
  have h_step_1004 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  refine ⟨fun O hO => ?_, fun D h hD hh => ?_⟩
  · obtain ⟨I, c, h_step_29086, hc⟩ := hCF k V (𝒜.U i) s (𝒜.t i) K (φ • aux_sym_245 𝒜.τ) κ O hU
      (𝒜.aux_sym_9165 i) hK hκ hO
    have aux_sym_4336 : κ⁻¹ * φ = c * aux_sym_211 (fun j => aux_sym_1508 j) (𝒜.t i ∘ I) :=
      eq_of_number_field_derivation_lem_2 hFE (h_step_11496 k V) aux_sym_1508 aux_sym_2511 hc
    obtain ⟨hc0, heq⟩ := aux_ne_zero_lem_254 h_step_18868 h_step_1004 aux_sym_4336
    refine ⟨I, ?_⟩
    rw [show aux_sym_211 aux_sym_1508 (𝒜.t i ∘ I) = aux_sym_211 (fun j => aux_sym_1508 j) (𝒜.t i ∘ I) from rfl, heq]
    exact aux_le_lem_8134 O h_step_29086 hc0
  · intro O hO
    obtain ⟨I, d, u, hd, ⟨c, h_step_29086, hc⟩, hu, aux_sym_6589⟩ :=
      hDF k V (𝒜.U i) s (𝒜.t i) K D (φ • aux_sym_245 𝒜.τ) κ h O hU (𝒜.aux_sym_9165 i) hK hκ hD hh hO
    let y : Fin V.dim → V.K := 𝒜.t i ∘ I
    let d' : Fin V.dim → Derivation ℚ V.K V.K := fun l => (d l).restrictScalars ℚ
    have hd' : ∀ a l, d' l (y a) = if a = l then 1 else 0 := hd
    have aux_sym_4336 : κ⁻¹ * φ = c * aux_sym_211 (fun j => aux_sym_1508 j) y :=
      eq_of_number_field_derivation_lem_2 hFE (h_step_11496 k V) aux_sym_1508 aux_sym_2511 hc
    obtain ⟨hc0, h_step_53807⟩ := aux_ne_zero_lem_254 h_step_18868 h_step_1004 aux_sym_4336
    have h_step_4516 : aux_sym_211 d' u = aux_sym_211 (fun j => aux_sym_1508 j) u * (Matrix.of fun j l => d' l (𝒜.τ j)).det :=
      matrix_det_eq_of_derivation_lem_18 aux_sym_2511 d' u
    have hjm : aux_sym_211 (fun j => aux_sym_1508 j) y * (Matrix.of fun j l => d' l (𝒜.τ j)).det = 1 :=
      matrix_det_eq_of_derivation_lem_13 aux_sym_2511 d' hd'
    have h_step_4656 : aux_sym_211 d' u = aux_sym_211 d u := rfl
    rw [h_step_4656] at h_step_4516
    have key : κ / φ * h * aux_sym_7846 (fun j => aux_sym_1508 j) u = (h * aux_sym_211 d u / ∏ a, u a) * c⁻¹ := by
      rw [eq_of_derivation_lem_439, ← h_step_53807]
      linear_combination (-(κ / φ * h * aux_sym_211 (fun j => aux_sym_1508 j) u / ∏ a, u a)) * hjm +
        (-(h / (∏ a, u a) * (κ / φ * aux_sym_211 (fun j => aux_sym_1508 j) y))) * h_step_4516
    refine ⟨u, fun a => ?_, ?_⟩
    · rcases hu a with ⟨l, hl⟩ | ⟨L, hlen, hl⟩
      · exact Or.inl ⟨l, hl.symm⟩
      · refine Or.inr ⟨I, L, hlen, ?_⟩
        rw [hl]
        exact eq_of_derivation_list_lem_13 (fun l x => by rw [eq_of_derivation_lem_461 aux_sym_1508 d' hd' l]; rfl) L h
    · rw [show aux_sym_7846 aux_sym_1508 u = aux_sym_7846 (fun j => aux_sym_1508 j) u from rfl, key, map_mul]
      exact one_le_mul aux_sym_6589 (aux_le_lem_8134 O h_step_29086 hc0)

end aux_sym_5167.V.AuxNs1303
