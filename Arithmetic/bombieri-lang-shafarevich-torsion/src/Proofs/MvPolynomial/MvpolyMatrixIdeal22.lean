import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation7
set_option autoImplicit false

noncomputable section
open MvPolynomial IsLocalRing aux_sym_4033
namespace aux_sym_7646.AuxNs4961
variable {N n d a b : ℕ} {L : Type} [Field L]

def aux_decl_721 (t : Lˣ) (g : GL (Fin N) L) : GL (Fin N) L := ⟨(t : L) • g.val, (t : L)⁻¹ • (g⁻¹).val, by simp [smul_smul], by simp [smul_smul]⟩

theorem aux_eq_lem_4687 (aux_sym_6682 : derivationMvpolyMatrixDef_4) (mv : matrixIdealRingHomDef_3) {J : Type} {G : J → aux_sym_123 N L} (h : ∀ j, (G j).IsHomogeneous d) (t : Lˣ) (g : GL (Fin N) L) :
    move (aux_decl_721 t g) (gen G) = move g (gen G) := by
  have s : ∀ j, subst (aux_decl_721 t g).val (G j) = C ((t : L) ^ d) * subst g.val (G j) := fun j => (aux_sym_6682 N L (G j)).2.2.2.1 t g.val d (h j)
  have s' : ∀ j, subst g.val (G j) = C (((t : L) ^ d)⁻¹) * subst (aux_decl_721 t g).val (G j) := fun j => by
    rw [s, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ t.ne_zero), map_one, one_mul]
  rw [← (mv N L ⊥ (aux_decl_721 t g)).2.2.2.2.1 J G, ← (mv N L ⊥ g).2.2.2.2.1 J G]
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_) <;> rintro _ ⟨j, rfl⟩
  · exact Set.mem_of_eq_of_mem (s j) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
  · exact Set.mem_of_eq_of_mem (s' j) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))

theorem eq_of_ideal_lem_62 (aux_sym_6682 : derivationMvpolyMatrixDef_4) (mv : matrixIdealRingHomDef_3) {J : Ideal (aux_sym_123 N L)} (h : AuxNs6188 n d a b J) (t : Lˣ) (g : GL (Fin N) L) :
    move (aux_decl_721 t g) J = move g J := by
  obtain ⟨ι, G, hG, rfl⟩ : ∃ (ι : Type) (G : ι → aux_sym_123 N L), (∀ j, (G j).IsHomogeneous d) ∧ J = aux_decl_279 (gen G) :=
    ⟨{f : aux_sym_123 N L // f ∈ J ∧ f.IsHomogeneous d}, Subtype.val, fun j => j.2.2,
      Ideal.ext fun f => (h.cut f).trans (by rw [gen, Subtype.range_val_subtype]; rfl)⟩
  rw [← (mv N L (gen G) (aux_decl_721 t g)).2.2.2.1, ← (mv N L (gen G) g).2.2.2.1, aux_eq_lem_4687 aux_sym_6682 mv hG]

theorem aux_sym_168 (O : ValuationSubring L) (l : Fin N) (g : GL (Fin N) L) :
    ∃ (t : Lˣ) (M : Matrix (Fin N) (Fin N) O), M.map O.subtype = (aux_decl_721 t g).val ∧ ∃ i j, IsUnit (M i j) := by
  have : Nonempty (Fin N) := ⟨l⟩
  obtain ⟨p, hp⟩ := Finite.exists_max fun p : Fin N × Fin N => O.valuation (g.val p.1 p.2)
  have z : g.val p.1 p.2 ≠ 0 := fun z => g.ne_zero (Matrix.ext fun i j => by simpa [z] using hp (i, j))
  have m : ∀ i j, (g.val p.1 p.2)⁻¹ * g.val i j ∈ O := fun i j => by
    obtain ⟨c, e⟩ := (O.valuation_le_iff _ _).1 (hp (i, j))
    rw [← e, mul_comm, mul_inv_cancel_right₀ z]
    exact c.2
  refine ⟨Units.mk0 _ (inv_ne_zero z), .of fun i j => ⟨_, m i j⟩, Matrix.ext fun i j => rfl, p.1, p.2, ?_⟩
  rw [show Matrix.of (fun i j => (⟨_, m i j⟩ : O)) p.1 p.2 = 1 from Subtype.ext (inv_mul_cancel₀ z)]
  exact isUnit_one

theorem aux_sym_296 (st : idealRingHomEvalDef_2) {J : Ideal (aux_sym_123 N L)} (h : AuxNs6188 n d a b J) (l : Fin N) : ∃ (k : Type) (_ : Field k) (φ : L →+* k) (x : Fin N → k), aux_sym_7508 J φ x := by
  by_contra n
  obtain ⟨e, he⟩ := (st N L J).2.2.2.2.1 1 (fun k _ φ x o => (n ⟨k, _, φ, x, o⟩).elim) l
  obtain ⟨P, p, q, r⟩ := h.integral L (RingHom.id L)
  refine X_ne_zero l (r _ (p.mem_of_pow_mem e ((q _).2 fun _ => ⟨0, ?_⟩)) (isHomogeneous_X L l))
  simpa only [map_id, mul_one, pow_zero, one_mul] using Ideal.mem_map_of_mem (map (RingHom.id L)) he

theorem aux_decl_21 (aux_sym_6682 : derivationMvpolyMatrixDef_4) (st : idealRingHomEvalDef_2) (mv : matrixIdealRingHomDef_3) (aux_sym_9701 : matrixIdealRingHomDef_2) (vb : matrixDetLinIndepDef_11) (mm : idealLocalRingDef_3) (aux_sym_5026 : auxDef_5211)
    (h_step_2333 : matrixDetIdealDef) : AuxNs163 := by
  intro N n d a b e L _ O _ I I' γ g a0 can aux_sym_1354 aux_sym_5355 fl eq
  rcases isEmpty_or_nonempty (Fin N) with _ | ⟨⟨l⟩⟩
  · exact ⟨1, fun i => isEmptyElim i⟩
  obtain ⟨e', γ', aux_sym_10497⟩ := aux_sym_5355.canonical
  obtain ⟨t, M, hM, aux_sym_3999⟩ := aux_sym_168 O l g
  obtain ⟨t', M', hM', h_step_40190⟩ := aux_sym_168 O l g⁻¹
  have m' : AuxNs6188 n d a b (aux_decl_279 (I'.map (map O.subtype))) := ((st N O I').2.2.2.2.2.2 L O.subtype).2.2.2.2 n d a b aux_sym_5355
  have m : AuxNs6188 n d a b (aux_decl_279 (I.map (map O.subtype))) := eq ▸ (aux_sym_9701 N n a b L _ g).2 d m'
  obtain ⟨c₀, r⟩ := aux_sym_5026 N n d a b e e' O L O.subtype I I' γ γ' (aux_decl_721 t g) can aux_sym_10497 m (by rw [eq_of_ideal_lem_62 aux_sym_6682 mv m', eq])
  obtain ⟨c₁, r'⟩ := aux_sym_5026 N n d a b e' e O L O.subtype I' I γ' γ (aux_decl_721 t' g⁻¹) aux_sym_10497 can m' (by
    rw [eq_of_ideal_lem_62 aux_sym_6682 mv m, eq, (mv N L _ g).2.2.1, mul_inv_cancel, (mv N L _ g).1])
  obtain ⟨h0, h1⟩ := h_step_2333 N n d a b e e' L O I I' γ γ' M c₀ can aux_sym_10497 aux_sym_1354 aux_sym_3999 (hM ▸ r)
  have h2 := (h_step_2333 N n d a b e' e L O I' I γ' γ M' c₁ aux_sym_10497 can (mm N n d a b O I' aux_sym_5355 fl) h_step_40190 (hM' ▸ r')).1
  have pr : (aux_decl_721 t' g⁻¹).val * (aux_decl_721 t g).val = ((t' : L) * t) • (1 : Matrix (Fin N) (Fin N) L) := by simp [aux_decl_721, smul_smul, mul_comm]
  have la : O.valuation ((t' : L) * t) ≤ 1 := (O.valuation_le_one_iff _).2 <| by
    have := congrFun (congrFun pr l) l
    rw [← hM, ← hM', ← Matrix.map_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    exact this ▸ ((M' * M) l l).2
  obtain ⟨k, _, φ, x, o⟩ := aux_sym_296 st m l
  replace o : aux_sym_7508 I (φ.comp O.subtype) x := (((st N O I).2.2.2.2.2.2 L O.subtype).2.1 k φ x).1.1 (((st N L _).2.2.2.1 k φ x).1.1 o)
  obtain ⟨w, c, li, sp, c0, v⟩ := can.2 k _ x o.1 o.2
  obtain ⟨aux_sym_9003, f1, v1⟩ := r k φ x w o ⟨li, sp⟩
  obtain ⟨aux_sym_6212, f2, v2⟩ := r' k φ _ _ aux_sym_9003 f1
  have v3 := v2 _ (v1 c v)
  have sc : ∀ y : Fin N → k, ((aux_decl_721 t' g⁻¹).val.map φ).mulVec (((aux_decl_721 t g).val.map φ).mulVec y) = φ ((t' : L) * t) • y := fun y => by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, pr, Matrix.map_smul' _ _ _ (map_mul φ), Matrix.map_one _ (map_zero φ) (map_one φ),
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have aux_sym_5719 := ((vb N n a e O k γ _ x w).2.2 b I can).1 c (φ ((t' : L) * t)) v
  have q := (vb N n a e O k γ (φ.comp O.subtype) _ _).2.1 aux_sym_6212.1 f2.1 _ (φ ((t' : L) * t) ^ b * c) v3 (by simpa only [sc] using aux_sym_5719)
  rw [← mul_assoc, mul_left_inj' c0, ← map_mul, ← map_pow] at q
  have q' := congrArg O.valuation (φ.injective q)
  rw [map_mul, map_pow] at q'
  have u := h1 a0 (((le_mul_of_one_le_left' h2).trans (q'.trans_le (pow_le_one' la b))).antisymm h0) aux_sym_5355
  have aux_sym_1850 : (M⁻¹).map O.subtype = (t : L)⁻¹ • (g⁻¹).val := left_inv_eq_right_inv (a := (aux_decl_721 t g).val)
    (by rw [← hM, ← Matrix.map_mul, M.nonsing_inv_mul u, Matrix.map_one _ (map_zero _) (map_one _)]) (aux_decl_721 t g).val_inv
  refine ⟨t, fun i j => ?_⟩
  have e1 : (t : L) * g.val i j = M i j := (congrFun (congrFun hM i) j).symm
  have e2 : (t : L)⁻¹ * (g⁻¹).val i j = M⁻¹ i j := (congrFun (congrFun aux_sym_1850 i) j).symm
  rw [e1, e2]
  exact ⟨(M i j).2, (M⁻¹ i j).2⟩

end aux_sym_7646.AuxNs4961
