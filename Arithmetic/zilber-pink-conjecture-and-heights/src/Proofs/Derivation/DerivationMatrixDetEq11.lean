import Proofs.Derivation.DerivationMvpolyMatrix95
import Proofs.Matrix.MatrixDetTraceEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961.P
open Matrix Finset aux_sym_6671.L
open AuxNs6498 (AuxNs38)
variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R] {N N' n : ℕ} {c : Fin N → aux_sym_5046 N B} {L : MatrixSumStruct N}

theorem aux_sym_3244 {S ι : Type} [CommRing S] [Algebra S B] (s : Finset ι) (D : ι → Derivation S B B) (x : B) :
    (∑ i ∈ s, D i) x = ∑ i ∈ s, D i x := map_sum (AddMonoidHom.mk' (fun D : Derivation S B B => D x) fun _ _ => rfl) D s
def linearMapDef_92 (c : Fin N → aux_sym_5046 N B) : aux_sym_3583 N B →ₗ[B] aux_sym_5046 N B := Fintype.linearCombination B c
theorem aux_eq_lem_7228 (c : Fin N → aux_sym_5046 N B) (x : aux_sym_3583 N B) : aux_decl_296 c x = linearMapDef_92 c x := rfl
theorem aux_eq_lem_2585 (c : Fin N → aux_sym_5046 N B) (j : Fin N) : aux_decl_296 c (Pi.single j 1) = c j := by simp [aux_decl_296, Pi.single_apply]
theorem eq_of_ring_hom_lem_58 (β : B →+* R) (c : Fin N → aux_sym_5046 N B) (x : aux_sym_3583 N B) : (aux_decl_296 c x).map β = aux_decl_296 (fun i => (c i).map β) (β ∘ x) := by
  ext p q; simp [aux_decl_296, Matrix.sum_apply]
theorem aux_eq_lem_10227 (β : B →+* R) (x : aux_sym_3583 N B) : (ad L B x).map β = ad L R (β ∘ x) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem aux_eq_lem_2050 {ι κ : Type} [Fintype κ] (β : B →+* R) (g : Matrix ι κ B) (x : κ → B) : β ∘ (g *ᵥ x) = g.map β *ᵥ (β ∘ x) :=
  funext fun i => β.map_mulVec g x i
theorem Lie.map (h : Lie c) (β : B →+* R) : Lie fun i => (c i).map β :=
  ⟨fun i j k => (congrArg β (h.1 i j k)).trans (map_neg β _), fun i j => by
    have := congrArg β.mapMatrix (h.2 i j)
    rw [map_sub, map_mul, map_mul] at this
    exact this.trans (eq_of_ring_hom_lem_58 β c fun k => c i k j)⟩
theorem aux_eq_lem_15942 (h : Lie c) (x y : aux_sym_3583 N B) : aux_decl_296 c (aux_decl_296 c x *ᵥ y) = aux_decl_296 c x * aux_decl_296 c y - aux_decl_296 c y * aux_decl_296 c x := by
  have e : ∀ i j, linearMapDef_92 c (c i *ᵥ Pi.single j 1) = c i * c j - c j * c i := fun i j => by
    rw [h.2, mulVec_single_one]; rfl
  conv_lhs => rw [aux_eq_lem_7228, aux_decl_296, pi_eq_sum_univ' y]
  simp only [aux_decl_296, sum_mulVec, smul_mulVec, mulVec_sum, mulVec_smul, map_sum, map_smul, e, smul_sub, sum_sub_distrib,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sum, smul_smul]
  congr 1
  all_goals first | rfl | exact sum_comm.trans (by simp only [mul_comm])
theorem of_matrix_lem_320 {c' : Fin N' → aux_sym_5046 N' B} {g : Matrix (Fin N') (Fin N) B} (h : ∀ j, g * c j = aux_decl_296 c' (g *ᵥ Pi.single j 1) * g)
    (x : aux_sym_3583 N B) : g * aux_decl_296 c x = aux_decl_296 c' (g *ᵥ x) * g := by
  conv_rhs => rw [aux_eq_lem_7228, pi_eq_sum_univ' x]
  simp only [aux_decl_296, mulVec_sum, mulVec_smul, map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact sum_congr rfl fun j _ => congrArg _ (h j)
theorem eq_of_matrix_ring_hom_lem_18 {c' : Fin N' → aux_sym_5046 N' B} {g : Matrix (Fin N') (Fin N) B} (h : ∀ x, g * aux_decl_296 c x = aux_decl_296 c' (g *ᵥ x) * g) (β : B →+* R) :
    ∀ x, g.map β * aux_decl_296 (fun i => (c i).map β) x = aux_decl_296 (fun i => (c' i).map β) (g.map β *ᵥ x) * g.map β := of_matrix_lem_320 fun j => by
  have := congrArg (·.map β) (h (Pi.single j 1))
  simp only [Matrix.map_mul, aux_eq_lem_2585, eq_of_ring_hom_lem_58, mulVec_single_one] at this ⊢
  exact this

section
variable (u : IsUnit (aux_sym_9261 L B).det)
include u
theorem aux_eq_lem_5150 {S T : aux_sym_5046 N B} (h : ∀ z x, z ⬝ᵥ aux_sym_9261 L B *ᵥ S *ᵥ x = z ⬝ᵥ aux_sym_9261 L B *ᵥ T *ᵥ x) : S = T :=
  ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (aux_lem_10768 fun z x => by rw [← mulVec_mulVec, ← mulVec_mulVec, h])
theorem aux_lem_2096 {x y : aux_sym_3583 N B} (e : ad L B x = ad L B y) : x = y :=
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 u) (funext fun i => by
    have := trace_eq_lem_82 (L := L) (Pi.single i 1) x
    rwa [e, ← trace_eq_lem_82, single_one_dotProduct, single_one_dotProduct] at this)
theorem aux_decl_300 {δ : aux_sym_5046 N B} (d : ∀ x, ad L B (δ *ᵥ x) = δ * ad L B x - ad L B x * δ) : ∃ y, δ = ad L B y := by
  let φ : aux_sym_3583 N B →ₗ[B] B := traceLinearMap _ B B ∘ₗ LinearMap.mulRight B δ ∘ₗ aux_sym_5248 L B
  obtain ⟨y, e⟩ : ∃ y, ∀ x, x ⬝ᵥ aux_sym_9261 L B *ᵥ y = (ad L B x * δ).trace := ⟨(aux_sym_9261 L B)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
  refine ⟨y, aux_eq_lem_5150 u fun a b => ?_⟩
  have := e (ad L B b *ᵥ a)
  rw [trace_eq_lem_82, aux_eq_lem_5927] at this
  rw [trace_eq_lem_82, trace_eq_lem_82, d, aux_eq_lem_5927]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L B a) _ (ad L B b)] at this ⊢
  exact this.symm
end

theorem eq_of_ring_hom_lem_248 (s : AuxNs38) (β : B →+* R) : (aux_sym_5325 s B).map β = aux_sym_5325 s R := by
  rw [aux_sym_5325, diagonal_map (map_zero β)]; simp [aux_sym_5325]
theorem aux_eq_lem_3286 (s : AuxNs38) : aux_sym_5325 s B ^ 3 = aux_sym_5325 s B := by
  rw [aux_sym_5325, diagonal_pow]
  refine congrArg _ (funext fun a => ?_)
  rw [Pi.pow_apply]
  generalize s.w a = w
  fin_cases w <;> norm_num
theorem aux_eq_lem_10016 (s : AuxNs38) (x : aux_sym_3583 s.N B) : ad s.L B (aux_sym_5325 s B *ᵥ x) = aux_sym_5325 s B * ad s.L B x - ad s.L B x * aux_sym_5325 s B := by
  ext p q
  simp only [aux_sym_5325, ad, mulVec_diagonal, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.sum_apply, Matrix.smul_apply,
    map_apply, smul_eq_mul, mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases z : s.L.c a p q = 0
  · simp [z]
  · have := congrArg (Nat.cast : ℕ → B) (s.aux_sym_8744 a q p z)
    push_cast at this
    linear_combination (-(x a * (s.L.c a p q : B))) * this

section
variable {I : Ideal B} (hI : I * I = ⊥)
local notation "q" => RingHom.mapMatrix (Ideal.Quotient.mk I)
theorem aux_decl_244 {S : aux_sym_5046 N B} : q S = 0 ↔ ∀ i j, S i j ∈ I := by
  simp only [← Matrix.ext_iff, RingHom.mapMatrix_apply, map_apply, Matrix.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
include hI
theorem aux_lem_185 {a b : B} (h : a ∈ I) (h' : b ∈ I) : a * b = 0 := hI.le (Ideal.mul_mem_mul h h')
theorem aux_sym_154 {S T : aux_sym_5046 N B} (h : q S = 0) (h' : q T = 0) : S * T = 0 :=
  Matrix.ext fun i j => mul_apply.trans (sum_eq_zero fun k _ => aux_lem_185 hI (aux_decl_244.1 h i k) (aux_decl_244.1 h' k j))
theorem aux_sym_10394 {g : aux_sym_5046 N B} (h : IsUnit (q g)) : IsUnit g := by
  obtain ⟨b, e⟩ := ((isUnit_iff_isUnit_det _).1 h).exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← RingHom.map_det, ← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at e
  exact (isUnit_iff_isUnit_det _).2 (.of_mul_eq_one (b * (2 - g.det * b)) (by linear_combination -aux_lem_185 hI e e))

theorem eq_zero_of_det_linear_map_lem (u : IsUnit (aux_sym_9261 L B).det) (ρ : aux_sym_3583 N B →ₗ[B] aux_sym_5046 N B) (h : ∀ x y, ρ (ρ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x)
    (e : ∀ x, q (ρ x) = q (ad L B x)) {η : aux_sym_5046 N B} (a : ∀ x, ad L B (η *ᵥ x) = η * ad L B x - ad L B x * η)
    (b : ∀ x, ρ (η *ᵥ x) = η * ρ x - ρ x * η) :
    ∃ ψ, q ψ = 0 ∧ ψ * η = η * ψ ∧ ∀ x, (1 + ψ) * ρ x = ad L B ((1 + ψ) *ᵥ x) * (1 + ψ) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, ρ = aux_sym_5248 L B + φ := ⟨ρ - aux_sym_5248 L B, (add_sub_cancel _ _).symm⟩
  simp only [LinearMap.add_apply, ← aux_eq_lem_15803] at h e b ⊢
  replace e : ∀ x, q (φ x) = 0 := fun x => add_eq_left.1 ((map_add _ _ _).symm.trans (e x))
  obtain ⟨T, hT⟩ := toBilin'.surjective (((LinearMap.mul B (aux_sym_5046 N B)).compl₁₂ (aux_sym_5248 L B) φ).compr₂ (traceLinearMap _ B B))
  have k : ∀ z x, z ⬝ᵥ aux_sym_9261 L B *ᵥ ((aux_sym_9261 L B)⁻¹ * T) *ᵥ x = (ad L B z * φ x).trace := fun z x => by
    rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u, ← toBilin'_apply', hT]; rfl
  have t : q T = 0 := aux_decl_244.2 fun i j => by
    rw [← toBilin'_single T i j, hT]
    exact I.sum_mem (t := univ) fun p _ => aux_decl_244.1 (show q (ad L B (Pi.single i 1) * φ (Pi.single j 1)) = 0 by
      rw [map_mul, e, mul_zero]) p p
  have z : q ((aux_sym_9261 L B)⁻¹ * T) = 0 := by rw [map_mul, t, mul_zero]
  generalize (aux_sym_9261 L B)⁻¹ * T = ψ at k z
  have v : ∀ S, q S = 0 → ∀ y, φ (S *ᵥ y) = 0 ∧ q (ad L B (S *ᵥ y)) = 0 := fun S p y => by
    have m : ∀ i, (S *ᵥ y) i ∈ I := fun i => I.sum_mem (t := univ) fun j _ => I.mul_mem_right _ (aux_decl_244.1 p i j)
    refine ⟨?_, aux_decl_244.2 fun i j => ?_⟩
    · rw [pi_eq_sum_univ' (S *ᵥ y), map_sum]
      exact sum_eq_zero fun i _ => (map_smul _ _ _).trans (Matrix.ext fun _ _ => aux_lem_185 hI (m i) (aux_decl_244.1 (e _) _ _))
    · rw [ad, Matrix.sum_apply]
      exact I.sum_mem fun l _ => I.mul_mem_right _ (m l)
  refine ⟨ψ, z, aux_eq_lem_5150 u fun z x => ?_, fun x => ?_⟩
  · have p : φ (η *ᵥ x) = η * φ x - φ x * η := by linear_combination (norm := noncomm_ring) b x - a x
    have r := k (η *ᵥ z) x
    rw [trace_eq_lem_82, a] at r
    rw [← mulVec_mulVec, ← mulVec_mulVec, k, p, trace_eq_lem_82, a]
    simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L B z) _ η] at r ⊢
    linear_combination r
  · have p : φ x + ψ * ad L B x = ad L B (ψ *ᵥ x) + ad L B x * ψ := aux_eq_lem_5150 u fun z y => by
      have r : ad L B (φ x *ᵥ y) + φ (ad L B x *ᵥ y) = ad L B x * φ y - φ y * ad L B x + (φ x * ad L B y - ad L B y * φ x) := by
        have := h x y
        rw [add_mulVec, aux_sym_5935, map_add, (v _ (e x) y).1, aux_eq_lem_5927] at this
        linear_combination (norm := noncomm_ring) this + aux_sym_154 hI (e x) (e y) - aux_sym_154 hI (e y) (e x)
      have r1 := k (ad L B z *ᵥ x) y
      have r2 := k (ad L B y *ᵥ z) x
      rw [trace_eq_lem_82, aux_eq_lem_5927] at r1 r2
      rw [add_mulVec, add_mulVec, mulVec_add, mulVec_add, dotProduct_add, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, k,
        trace_eq_lem_82, ← trace_add, ← mul_add, r, trace_eq_lem_82, trace_eq_lem_82, aux_eq_lem_5927, aux_eq_lem_5927]
      simp only [mul_sub, mul_add, sub_mul, trace_sub, trace_add, ← mul_assoc, trace_mul_cycle (ad L B z) _ (ad L B x),
        trace_mul_cycle (ad L B z) _ (ad L B y)] at r1 r2 ⊢
      linear_combination -r1 - r2
    rw [add_mulVec, one_mulVec, aux_sym_5935]
    linear_combination (norm := noncomm_ring) p + aux_sym_154 hI z (e x) - aux_sym_154 hI (v _ z x).2 z
end

theorem aux_lem_4397 : idealDef_46 := fun s A B _ _ P φ ok un I g hI ⟨g1, g2, aux_sym_8244⟩ => by
  obtain ⟨b, hb⟩ := un.1.exists_left_inv
  have lie := Lie.map ok.lie φ
  have aux_sym_10146 : P.ad φ (φ ∘ P.h) ^ 3 = P.ad φ (φ ∘ P.h) := by
    have := congrArg φ.mapMatrix ok.aux_sym_8744.1
    rwa [map_pow, RingHom.mapMatrix_apply, eq_of_ring_hom_lem_58] at this
  have mp : ∀ x, (Ideal.Quotient.mk I).mapMatrix (P.ad φ x) = P.ad ((Ideal.Quotient.mk I).comp φ) (Ideal.Quotient.mk I ∘ x) :=
    fun x => eq_of_ring_hom_lem_58 _ _ x
  have aux_sym_7858 := aux_eq_lem_3286 (B := B) s
  have aux_sym_3657 : (Ideal.Quotient.mk I).mapMatrix (g * P.ad φ (φ ∘ P.h) - aux_sym_5325 s B * g) = 0 := by
    rw [map_sub, map_mul, map_mul, mp, sub_eq_zero]
    exact aux_sym_8244.trans (congrArg (· * _) (eq_of_ring_hom_lem_248 s _).symm)
  have aux_sym_1602 := aux_eq_lem_15942 lie (φ ∘ P.h)
  change ∀ y, P.ad φ (P.ad φ _ *ᵥ y) = P.ad φ _ * P.ad φ y - P.ad φ y * P.ad φ _ at aux_sym_1602
  unfold aux_sym_5294
  generalize P.ad φ (φ ∘ P.h) = θ at aux_sym_10146 aux_sym_3657 aux_sym_1602
  have de := aux_eq_lem_10016 (B := B) s
  generalize aux_sym_5325 s B = η at aux_sym_7858 aux_sym_3657 de
  obtain ⟨g₀, a1, a2⟩ : ∃ g₀, g₀ * θ = η * g₀ ∧ (Ideal.Quotient.mk I).mapMatrix g₀ = (Ideal.Quotient.mk I).mapMatrix g := by
    refine ⟨(1 - η ^ 2) * g * (1 - θ ^ 2) + b • (η ^ 2 * g * θ ^ 2 + η * g * θ), ?_, ?_⟩
    · rw [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul]
      exact congrArg₂ (· + b • ·) (by linear_combination (norm := noncomm_ring) aux_sym_7858 * g * (1 - θ ^ 2) - (1 - η ^ 2) * g * aux_sym_10146)
        (by linear_combination (norm := noncomm_ring) η ^ 2 * g * aux_sym_10146 - aux_sym_7858 * g * θ ^ 2)
    · obtain ⟨W, hW⟩ : ∃ W, W = g * θ - η * g := ⟨_, rfl⟩
      have e1 : η ^ 2 * g * θ ^ 2 + η * g * θ = η ^ 2 * g + η ^ 2 * g + (η ^ 2 * (η * W + W * θ) + η * W) := by
        rw [hW]; linear_combination (norm := noncomm_ring) η * aux_sym_7858 * g
      have e2 : (1 - η ^ 2) * g * (1 - θ ^ 2) + η ^ 2 * g = g - (1 - η ^ 2) * (η * W + W * θ) := by
        rw [hW]; linear_combination (norm := noncomm_ring) η * aux_sym_7858 * g
      rw [← hW] at aux_sym_3657
      rw [e1, smul_add, ← two_smul B (η ^ 2 * g), smul_smul, hb, one_smul, ← add_assoc, e2, Algebra.smul_def]
      simp only [map_add, map_sub, map_mul, aux_sym_3657, mul_zero, zero_mul, add_zero, sub_zero]
  obtain ⟨G, rfl⟩ := aux_sym_10394 hI ((congrArg IsUnit a2).mpr g1)
  have a3 : θ * G⁻¹.1 = G⁻¹.1 * η := by rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, ← a1, Units.inv_mul_cancel_left]
  obtain ⟨ψ, p1, p2, aux_sym_838⟩ := eq_zero_of_det_linear_map_lem hI un.2 (LinearMap.mulLeft B G.1 ∘ₗ LinearMap.mulRight B G⁻¹.1 ∘ₗ linearMapDef_92 _ ∘ₗ G⁻¹.1.mulVecLin)
    (fun x y => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mulVecLin_apply, ← aux_eq_lem_7228]
      rw [mulVec_mulVec, Units.inv_mul_cancel_left, ← mulVec_mulVec, aux_eq_lem_15942 lie]
      simp only [mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left]) (fun x => by
      have := g2 (Ideal.Quotient.mk I ∘ (G⁻¹.1 *ᵥ x))
      rw [← mp, ← RingHom.mapMatrix_apply, ← a2, RingHom.mapMatrix_apply _ G.1, ← aux_eq_lem_2050, mulVec_mulVec, Units.mul_inv,
        one_mulVec, ← aux_eq_lem_10227] at this
      refine ((map_mul _ _ _).trans (congrArg _ (map_mul _ _ _))).trans ((mul_assoc _ _ _).symm.trans
        ((congrArg (· * _) this).trans ?_))
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, ← map_mul, Units.mul_inv_cancel_right]) de fun x => by
      change G.1 * (P.ad φ (G⁻¹.1 *ᵥ η *ᵥ x) * _) = η * (G.1 * (P.ad φ _ * _)) - G.1 * (P.ad φ _ * _) * η
      rw [mulVec_mulVec, ← a3, ← mulVec_mulVec, aux_sym_1602, ← mul_assoc η, ← a1]
      simp only [mul_sub, sub_mul, mul_assoc, a3]
      rfl
  refine ⟨(1 + ψ) * G.1, ⟨(aux_sym_10394 hI (by rw [map_add, p1, add_zero, map_one]; exact isUnit_one)).mul G.isUnit, fun x => ?_,
    by rw [mul_assoc, a1, ← mul_assoc, add_mul, p2, ← mul_assoc, mul_add, one_mul, mul_one]⟩,
    aux_decl_244.1 (by rw [map_sub, map_mul, map_add, p1, add_zero, map_one, one_mul, a2, sub_self])⟩
  have := aux_sym_838 (G.1 *ᵥ x)
  change _ * (G.1 * (P.ad φ (G⁻¹.1 *ᵥ G.1 *ᵥ x) * _)) = _ at this
  rw [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_mulVec] at this
  rw [← mul_assoc (ad _ _ _), ← this]
  simp only [mul_assoc, Units.inv_mul, mul_one]

end aux_sym_6671.aux_sym_7961.P
