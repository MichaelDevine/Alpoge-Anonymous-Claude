import Proofs.Ideal.IdealRingHomPrimeMem
import Proofs.Polynomial.PolyMatrixDet61
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_5200
open Matrix MvPowerSeries aux_sym_6424
open aux_sym_7836 (AuxNs4060)

variable {n l p : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A : Type} [CommRing A]

theorem aux_eq_lem_12750 (d : Derivation ℤ A A) (M N : aux_sym_5046 n A) : (M * N).map d = M.map d * N + M * N.map d := by
  ext i j
  simp [mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]
theorem aux_lem_25126 (d : Derivation ℤ A A) (M : aux_sym_5046 n A) (v : aux_sym_3583 n A) : d ∘ (M *ᵥ v) = M.map d *ᵥ v + M *ᵥ (d ∘ v) := by
  ext i
  simp [mulVec, dotProduct, Finset.sum_add_distrib, mul_comm, add_comm]
theorem eq_of_derivation_lem_610 (d : Derivation ℤ A A) (v : aux_sym_3583 n A) : (ad H.L A v).map d = ad H.L A (d ∘ v) := by
  ext i j
  simp [sum_eq_lem_148, mul_comm]
theorem aux_lem_5108 {I : Ideal A} {M : aux_sym_5046 n A} (h : ∀ i j, M i j ∈ I) (P Q : aux_sym_5046 n A) (i j) : (P * (M * Q)) i j ∈ I := by
  simp only [Matrix.mul_apply]
  exact sum_mem fun _ _ => I.mul_mem_left _ (sum_mem fun _ _ => I.mul_mem_right _ (h _ _))
theorem aux_eq_lem_2000 (d : aux_sym_10287 A) (a b : A) : d (a * b) = a * d b + b * d a := d.leibniz a b
theorem aux_eq_zero_lem_1323 (d : aux_sym_10287 A) : d 1 = 0 := d.map_one_eq_zero
theorem aux_eq_lem_910 (d : aux_sym_10287 A) (a : A) (k : ℕ) : d (a ^ k) = k * (a ^ (k - 1) * d a) := by
  rw [d.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
def derivationDef_116 {R : Type} [CommRing R] [Algebra R A] (d : Derivation R A A) : aux_sym_10287 A := d.restrictScalars ℤ
variable (p H μ A) in
def aux_sym_10281 : aux_sym_5046 n A := diagonal fun i => (p : A) ^ (1 + H.wt i ⬝ᵥ μ).toNat
theorem aux_eq_lem_7005 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) : aux_sym_10281 p H μ A * aux_sym_2935 p H μ A = (p : A) ^ 2 • 1 := by
  rw [aux_sym_10281, aux_sym_2935, diagonal_mul_diagonal, smul_one_eq_diagonal]
  congr 1
  ext i
  have := abs_le.1 (w i)
  rw [← pow_add]; congr 1; omega

variable {m : ℕ}
def aux_decl_266 (i : Fin m) : aux_sym_10287 (aux_sym_4890 m A) := derivationDef_116 (pderiv i)
theorem aux_eq_zero_lem_644 (i : Fin m) (c : A) : aux_decl_266 i (C c : aux_sym_4890 m A) = 0 := pderiv_C
variable {φ₀ : A →+* A} {φ : aux_sym_4890 m A →+* aux_sym_4890 m A} (h : ringHomDef_14 p φ₀ φ) (hp : p.Prime)
include h hp
theorem aux_sym_4188 (i) : φ (X i) ∈ aux_sym_2169 (Fin m) A := h.2.2.1 i ▸ Ideal.pow_mem_of_mem _ (aux_mem_lem_1690 i) _ hp.pos
theorem aux_mem_lem_93 {k} {f : aux_sym_4890 m A} (a : f ∈ aux_sym_2169 (Fin m) A ^ k) : φ f ∈ aux_sym_2169 (Fin m) A ^ k :=
  mem_of_ideal_ring_hom_lem (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact aux_sym_4188 h hp i)) a
theorem sum_eq_lem_499 (d : aux_sym_10287 (aux_sym_4890 m A)) (h0 : ∀ c, d (C c) = 0) (f) : d (φ f) = ∑ i, d (φ (X i)) * φ (aux_decl_266 i f) :=
  aux_decl_49 inferInstance φ (aux_sym_4188 h hp) d (fun c => by rw [h.2.2.2, h0]) f
omit h hp

theorem aux_sym_1652 (fb : aux_sym_10213) : ringHomDef_120 := fun n l H s => (fb n l H s).imp fun c hc => ⟨hc.1, fun Λ p μ hp cp w m R _ a ok A _ m' R' _ a'
    Λ' m'' φ₀ φ x x' G G' Γ h_step_33489 h f f' aux_sym_1126 => by
  have aux_sym_4565 := lift hp h.2.1 h.2.2.1 h.2.2.2
  have F := (((hc.2 Λ p μ hp cp w m R a ok _ φ x (aux_sym_287 h.1) aux_sym_4565).2 G f).2.1)
  obtain ⟨⟨g, hg, e⟩, F', -⟩ := (hc.2 Λ' p μ hp cp w m' R' a' h_step_33489 _ φ x' (aux_sym_287 h.1) aux_sym_4565).2 G' f'
  let θ : aux_sym_10287 (aux_sym_4890 m'' A) → aux_sym_5046 n (aux_sym_4890 m'' A) := fun d => Γ.map d + Γ * ad H.L _ (∑ j, d (x (a.t j)) • fun c => x (a.A j c)) -
    ad H.L _ (∑ j, d (x' (a'.t j)) • fun c => x' (a'.A j c)) * Γ
  have om : ∀ (d : aux_sym_10287 (aux_sym_4890 m'' A)), (∀ c, d (C c) = 0) → ∀ {k} (t : Fin k → aux_sym_4890 m'' A) (B : Fin k → aux_sym_3583 n (aux_sym_4890 m'' A)),
      ad H.L _ (∑ j, d (φ (t j)) • fun c => φ (B j c)) =
        ∑ i, d (φ (X i)) • (ad H.L _ (∑ j, aux_decl_266 i (t j) • fun c => B j c)).map φ := fun d h0 k t B => by
    simp only [← aux_eq_lem_10227, ← L.aux_sym_8511, ← L.sum_eq_of_finset_lem_161]
    congr 1
    ext1 c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_eq_lem_499 h hp d h0 (t j), Finset.sum_mul]
    simp only [mul_assoc]
  have key : ∀ d : aux_sym_10287 (aux_sym_4890 m'' A), (∀ c, d (C c) = 0) → G' * θ d = (∑ i, d (φ (X i)) • (θ (aux_decl_266 i)).map φ) * G := fun d h0 => by
    have e1 := congrArg (·.map d) aux_sym_1126
    have e2 := F d
    have aux_sym_7858 := F' d
    simp only [aux_eq_lem_12750] at e1
    simp only [derivationRingHomSumDef, RingHom.comp_apply] at e2 aux_sym_7858
    have aux_sym_755 : ∑ i, d (φ (X i)) • (θ (aux_decl_266 i)).map φ = (Γ.map φ).map d +
        Γ.map φ * ad H.L _ (∑ j, d (φ (x (a.t j))) • fun c => φ (x (a.A j c))) -
        ad H.L _ (∑ j, d (φ (x' (a'.t j))) • fun c => φ (x' (a'.A j c))) * Γ.map φ := by
      rw [om d h0, om d h0, show (Γ.map φ).map d = ∑ i, d (φ (X i)) • (Γ.map (aux_decl_266 i)).map φ from Matrix.ext fun i j => by
        simpa [Matrix.sum_apply] using sum_eq_lem_499 h hp d h0 (Γ i j), Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [θ, ← RingHom.mapMatrix_apply φ, map_sub, map_add, map_mul, smul_sub, smul_add, mul_smul_comm, smul_mul_assoc]
    rw [aux_sym_755]
    simp only [θ]
    replace aux_sym_1126 : _ = _ := aux_sym_1126
    generalize ad H.L _ (∑ j, d (x (a.t j)) • fun c => x (a.A j c)) = u at *
    generalize ad H.L _ (∑ j, d (φ (x' (a'.t j))) • fun c => φ (x' (a'.A j c))) = v at *
    linear_combination (norm := noncomm_ring) e1 + aux_sym_1126 * u + Γ.map φ * e2 - aux_sym_7858 * Γ - v * aux_sym_1126
  have all : ∀ k, ∀ d : aux_sym_10287 (aux_sym_4890 m'' A), (∀ c, d (C c) = 0) → ∀ i j, θ d i j ∈ aux_sym_2169 (Fin m'') A ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      refine fun d h0 i j => aux_lem_2370 (h.1.1.pow 2) ?_
      have := aux_lem_5108 (I := aux_sym_2169 (Fin m'') A ^ (k + 1)) (M := ∑ i, d (φ (X i)) • (θ (aux_decl_266 i)).map φ) (fun i j => by
        rw [Matrix.sum_apply]
        refine sum_mem fun q _ => aux_mem_lem_1848 ?_ (aux_mem_lem_93 h hp (ih _ (aux_eq_zero_lem_644 q) i j))
        rw [h.2.2.1, aux_eq_lem_910]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
          (Ideal.pow_mem_of_mem _ (aux_mem_lem_1690 q) _ (by have := hp.two_le; omega))))
        (g⁻¹ * aux_sym_10281 p H μ _) G i j
      rwa [← key d h0, e, ← mul_assoc, mul_assoc g⁻¹, ← mul_assoc (aux_sym_10281 p H μ _), aux_eq_lem_7005 w, smul_mul_assoc, one_mul,
        mul_smul_comm, nonsing_inv_mul _ (det_lem_27 hg), smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul,
        ← map_natCast (C : A →+* aux_sym_4890 m'' A), ← map_pow] at this
  exact fun d h0 => sub_eq_zero.1 (Matrix.ext fun i j => aux_lem_465 inferInstance fun k => all k d h0 i j)⟩

end aux_sym_6671.aux_sym_4504.aux_sym_5200
