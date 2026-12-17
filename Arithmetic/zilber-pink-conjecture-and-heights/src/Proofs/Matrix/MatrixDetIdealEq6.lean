import Proofs.Matrix.MatrixSubmodulePrimeDefs
import Proofs.Matrix.MatrixDetIdealMem
import Proofs.Derivation.DerivationMvpolyPoly61
import Proofs.Polynomial.PolyIdealLocalRingDefs
import Proofs.IntermediateField.IntermediateFieldMatrixTrace3
import Proofs.Matrix.MatrixDetTrace40

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.AuxNs4163
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424 aux_sym_8820
open aux_sym_7836 (AuxNs4060)
open aux_sym_5566.aux_sym_10 (aux_sym_78 aux_sym_2003)
open AuxNs6498 (aux_decl_38 aux_sym_79)
open LT.A (aux_sym_5908)
variable {n p : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem aux_lem_31726 (w : auxDef_6781) (e : Loc p) : aux_sym_6695 p e.W = IsLocalRing.maximalIdeal e.W := by
  obtain ⟨-, h, d⟩ := (w.2 p e).1
  exact (congrArg (fun a => Ideal.span {a}) (Subtype.ext e.hϖ.symm)).trans d.symm
theorem aux_sym_228 (w : auxDef_6781) (e : Loc p) : AuxNs254 p e.ι := by
  obtain ⟨-, P, -, -, -, -, r, -⟩ := w.2 p e
  have loc : ∀ a, IsUnit (e.ι a) → IsUnit a := fun a u => by
    obtain ⟨y, hy⟩ := u.exists_right_inv
    have t : (a.1.1 : ℂ) * y = 1 := congrArg Subtype.val hy
    exact .of_mul_eq_one ⟨a.1⁻¹, show (a.1.1 : ℂ)⁻¹ ∈ e.w.V from (inv_eq_of_mul_eq_one_right t).symm ▸ y.2⟩
      (Subtype.ext (mul_inv_cancel₀ fun z => left_ne_zero_of_mul_eq_one t (congrArg Subtype.val z)))
  refine ⟨e.v.hp.1, P.2, fun a => ?_, loc, fun x => (r x).imp fun a h u => ?_, fun a b h =>
    Subtype.ext (Subtype.ext (congrArg Subtype.val h :))⟩
  · exact Ideal.mem_span_singleton.symm.trans ((SetLike.ext_iff.1 (aux_lem_31726 w e) a).trans (not_congr ⟨fun u => u.map e.ι, loc a⟩))
  · obtain ⟨y, hy⟩ := u.exists_right_inv
    have := (e.v.ν.map_mul _ _).symm.trans ((congrArg (fun z : e.w.V => e.v.ν z.1) hy).trans e.v.ν.map_one)
    exact (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) h ((e.aux_sym_3482 _).1 y.2)).ne this
theorem aux_lem_27561 (w : auxDef_6781) : complexDef_388 := ⟨fun _ h => (ring_hom_complex_lt_lem_5 h).imp fun _ h p e o => h p _ _ _ (aux_sym_228 w e) o, fun p e o =>
  ⟨fun x k f => exists_of_ring_hom_prime_lem e.v.hp.1 (w.2 p e).2.1.1 (w.2 p e).2.2.2.1 (.id _) (aux_lem_31726 w e ▸ inferInstance : (aux_sym_6695 p e.W).IsPrime) k x
    (by rw [f, sub_self]; exact dvd_zero _), fun _ _ _ => (aux_sym_228 w e).aux_lem_156 o, (aux_sym_228 w e).zeta (w.2 p e).2.2.2.1⟩⟩

theorem aux_sym_138 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) {g : aux_sym_5046 n ℂ} (h : ∀ σ : aux_sym_5908, g.map σ = g) : ∃ θ, aux_decl_38 θ = g := by
  choose θ t using fun i j => LT.A.eq_of_complex_lem_251 a2 fun σ => congrFun₂ (h σ) i j
  exact ⟨of θ, Matrix.ext t⟩
theorem aux_lem_14785 {L : MatrixSumStruct n} {g : aux_sym_5046 n A} (τ : A →+* B) (i : Function.Injective τ) (h : aux_sym_6671.L.aux_sym_10576 L (g.map τ)) : aux_sym_6671.L.aux_sym_10576 L g := fun x => by
  have a : ∀ v, (ad L A v).map τ = ad L B (τ ∘ v) := fun v => Matrix.ext fun _ _ => by simp [ad, Matrix.sum_apply]
  exact Matrix.map_injective i (show (g * _).map τ = (_ * g).map τ by rw [Matrix.map_mul, Matrix.map_mul, a, a, h, aux_eq_lem_1058])
theorem aux_lem_6958 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) : primeComplexDef_6 := fun D p v g g' y hy hp hm e fx gy hV => by
  have t : ∀ θ θ' : aux_sym_5046 D.n ℚ, L.aux_sym_10576 D.L (aux_decl_38 θ) → θ * θ' = 1 → aux_decl_38 θ *ᵥ aux_sym_135 y = aux_sym_135 y → D.Hom D θ ∧ aux_sym_79 θ y = y := fun θ θ' a b c => by
    have q : (θ.map (Rat.castHom ℝ)).map Complex.ofRealHom = aux_decl_38 θ := Matrix.ext fun _ _ => Complex.ofReal_ratCast _
    have f : aux_sym_79 θ y = y := funext fun i => Complex.ofReal_injective
      (congrFun ((L.eq_of_matrix_lem_759 _ y).trans ((congrArg (· *ᵥ aux_sym_135 y) q).trans c)) i)
    exact ⟨⟨aux_lem_14785 (Rat.castHom ℂ) Rat.cast_injective a, fun x hx => R.aux_mem_lem_1171 (g' := θ'.map (Rat.castHom ℝ))
      (aux_lem_14785 Complex.ofRealHom Complex.ofReal_injective (q ▸ a)) ((Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (by
        rw [b]; exact Matrix.map_one _ (map_zero _) (map_one _))) (connectedComponentIn_subset _ _ hy) (Set.mem_of_eq_of_mem f hy)
      ((connectedComponentIn_eq hy).le hx)⟩, f⟩
  obtain ⟨θ', rfl⟩ := aux_sym_138 a2 (g := g') fun σ => right_inv_eq_right_inv (A := g) (by
    rw [← fx σ, ← Matrix.map_mul, e]; exact Matrix.map_one _ (map_zero σ) (map_one σ)) e
  obtain ⟨θ, rfl⟩ := aux_sym_138 a2 fx
  have e' : θ * θ' = 1 := Matrix.map_injective (Rat.cast_injective (α := ℂ)) ((Matrix.map_mul (f := Rat.castHom ℂ)).trans
    (e.trans (Matrix.map_one _ Rat.cast_zero Rat.cast_one).symm))
  have c : (∏ s : Fin D.n × Fin D.n, (θ s.1 s.2).den * (θ' s.2 s.1).den).Coprime p :=
    .prod_left fun s _ => (coprime_lem_18 hp v.lt (hV _ _).1).mul_left (coprime_lem_18 hp v.lt (hV _ _).2)
  have aux_sym_9054 : ∀ (q : ℚ) (d : ℕ), q.den ∣ d → (d * q).den = 1 := fun q d ⟨r, h⟩ => by
    rw [show d * q = (r * q.num : ℤ) by rw [h]; push_cast; rw [← q.mul_den_eq_num]; ring, Rat.den_intCast]
  have aux_sym_3308 := fun i j => Finset.dvd_prod_of_mem (fun s : Fin D.n × Fin D.n => (θ s.1 s.2).den * (θ' s.2 s.1).den)
    (Finset.mem_univ (i, j))
  exact ⟨θ, rfl, ⟨_, c, Finset.prod_pos fun _ _ => mul_pos (Rat.den_pos _) (Rat.den_pos _), (t θ θ' hm e' gy).1, θ',
    (t θ' θ (hm.aux_decl_130 e) (mul_eq_one_comm.1 e') (by rw [← gy, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec, gy])).1,
    mul_eq_one_comm.1 e', e', fun i j => ⟨aux_sym_9054 _ _ (dvd_of_mul_right_dvd (aux_sym_3308 i j)), aux_sym_9054 _ _ (dvd_of_mul_left_dvd (aux_sym_3308 i j))⟩⟩, (t θ θ' hm e' gy).2⟩

theorem aux_lem_22552 {P d : aux_sym_5046 n A} (u : IsUnit P.det) (τ : A →+* A) (h : P⁻¹ * P.map τ * d.map τ = d * (P⁻¹ * P.map τ)) :
    (P * d * P⁻¹).map τ = P * d * P⁻¹ := by
  rw [Matrix.map_mul, Matrix.map_mul, aux_lem_25977 u, ← mul_nonsing_inv_cancel_left P (P.map τ * _) u, ← mul_assoc P⁻¹, h,
    ← mul_assoc, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (τ.map_det P ▸ u.map τ)]
theorem aux_lem_23017 {τ : A →+* A} {P : aux_sym_5046 n A} {x : aux_sym_3583 n A} (h : P.map τ = P) (h' : ∀ i, τ (x i) = x i) (i) : τ ((P *ᵥ x) i) = (P *ᵥ x) i :=
  (congrFun (aux_eq_lem_1058 τ P x) i).symm.trans (by rw [h, show τ ∘ x = x from funext h'])
def aux_sym_5827 (e : Loc p) : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem aux_injective_lem_269 (e : Loc p) : Function.Injective (aux_sym_5827 e) := fun _ _ h => Subtype.ext (Subtype.ext h)
theorem aux_sym_7138 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_8840 : complexDef_388) : AuxNs3054 := fun D C g _ => by
  classical
  obtain ⟨-, u, al, -⟩ := g.aux_sym_8571
  replace u := (isUnit_iff_isUnit_det _).1 u
  choose c hc using fun s : Fin D.n × Fin D.n => aux_sym_8840.1 _ (al s.1 s.2)
  obtain ⟨c₀, h₀⟩ := aux_sym_8840.1 g.P₀.det⁻¹ (mem_algebraicClosure_iff.1 (inv_mem (by
    rw [det_apply']
    exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => mem_algebraicClosure_iff.2 (al _ _)))))
  refine ⟨∑ s, c s + c₀ + 2, by omega, fun p _ e eg o => ?_⟩
  subst eg
  obtain ⟨P, hP⟩ : ∃ P : aux_sym_5046 D.n e.W, P.map (aux_sym_5827 e.toLoc) = e.P₀ := by
    choose P hP using fun i j => hc (i, j) p e.toLoc (by
      have := Finset.single_le_sum (fun s _ => Nat.zero_le (c s)) (Finset.mem_univ (i, j)); omega)
    exact ⟨of P, Matrix.ext hP⟩
  obtain ⟨d, hd⟩ := h₀ p e.toLoc (by omega)
  have v : IsUnit P.det := .of_mul_eq_one d (aux_injective_lem_269 _ (by
    rw [map_mul, map_one, RingHom.map_det, RingHom.mapMatrix_apply, hP]
    exact (congrArg _ hd).trans (mul_inv_cancel₀ u.ne_zero)))
  have hP' := (aux_lem_25977 v (aux_sym_5827 e.toLoc)).trans (congrArg _ hP)
  have f : P.map e.ringHomDef_149 = P := Matrix.ext fun i j => aux_injective_lem_269 _ ((e.hK.1 _).trans
    ((congrArg e.v.σ (congrFun₂ hP i j)).trans ((e.fix.2.2 i j).trans (congrFun₂ hP i j).symm)))
  refine ⟨⟨P, P⁻¹, hP, hP'⟩, fun J x k aux_sym_5952 hx => ?_⟩
  choose z hz using fun i => (aux_sym_8840.2 p e.toLoc (by omega)).1 _ k (aux_lem_23017 f (fun i => (hx i).1) i)
  obtain ⟨θ, hθ⟩ := aux_sym_138 a2 (g := e.P₀ * diagonal (fun i => if i ∈ J then 1 else 0) * e.P₀⁻¹) fun σ => aux_lem_22552 u σ.toRingHom (by
    rw [diagonal_map (map_zero _)]
    exact of_complex_lem_714.2 fun i j h => by simp [aux_sym_5952 σ i j h, apply_ite σ])
  refine ⟨θ *ᵥ fun i => z i, fun i => if i ∈ J then (P⁻¹ *ᵥ fun i => z i) i else 0, ?_, fun i => ?_⟩
  · rw [show aux_sym_135 (aux_sym_8218 (θ *ᵥ fun i => z i)) = aux_decl_38 θ *ᵥ fun i => z i from funext fun i => by simp [aux_sym_135, aux_sym_8218, mulVec, dotProduct], hθ,
      ← mulVec_mulVec, ← mulVec_mulVec, ← hP']
    refine congrArg _ (funext fun i => ?_)
    rw [mulVec_diagonal, show (fun i => (z i : ℂ)) = aux_sym_5827 e.toLoc ∘ fun i => z i from funext fun i => (map_intCast _ _).symm, aux_eq_lem_1058]
    by_cases h : i ∈ J <;> simp [h, aux_sym_5827]
  by_cases h : i ∈ J
  · simp only [if_pos h]
    refine ⟨aux_lem_23017 ((aux_lem_25977 v _).trans (congrArg _ f)) (fun _ => map_intCast _ _) i, fun b => (b h).elim, ?_⟩
    rw [← one_mulVec x, ← nonsing_inv_mul _ v, ← mulVec_mulVec, ← Pi.sub_apply, ← mulVec_sub, mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (dvd_sub_comm.1 (hz j)).mul_left _
  · simp [h, (hx i).2 h]

end aux_sym_6671.aux_sym_6390.AuxNs4163
