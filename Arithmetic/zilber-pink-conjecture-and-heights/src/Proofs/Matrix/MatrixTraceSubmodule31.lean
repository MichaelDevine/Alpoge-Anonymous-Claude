import Proofs.Polynomial.PolyMatrixTraceEq2
import Proofs.Matrix.MatrixDetRingHomEq4
import Proofs.Matrix.MatrixDetRingHom14

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs5441
open Matrix aux_sym_9078 AuxStruct26
open W (aux_sym_816 aux_sym_1372 aux_sym_11009 aux_sym_4831 Pair matrixDef_334)
open aux_sym_10278 (aux_decl_777 aux_sym_9049 aux_sym_8639 AuxNs2478 aux_sym_8690 aux_sym_74 AuxNs2893 AuxNs163 aux_sym_3395)
variable {m g g' X Y B₁ : ℕ}
section
variable {R R' : Type} [CommRing R] [CommRing R'] {ψ e e₂ A A' : aux_sym_5046 m R} {B B' : AuxNs196 g' R} {S T : Matrix (aux_sym_6975 g) (Fin m ⊕ aux_sym_6975 g') R}
  {S' T' : Matrix (Fin m ⊕ aux_sym_6975 g') (aux_sym_6975 g) R}
variable (S S') in
def aux_sym_5344 : aux_sym_5046 m R × AuxNs196 g' R →ₗ[R] AuxNs196 g R where
  toFun x := S * fromBlocks x.1 0 0 x.2 * S'
  map_add' x y := by rw [← Matrix.add_mul, ← Matrix.mul_add, fromBlocks_add]; simp
  map_smul' c x := by rw [← Matrix.smul_mul, ← Matrix.mul_smul, fromBlocks_smul]; simp
theorem aux_eq_lem_7111 : aux_sym_5344 S S' (A, B) = S * fromBlocks A 0 0 B * S' := rfl
theorem aux_eq_lem_14354 (f : R →+* R') : (aux_sym_5344 S S' (A, B)).map f = aux_sym_5344 (S.map f) (S'.map f) (A.map f, B.map f) := by
  simp [aux_eq_lem_7111, Matrix.map_mul, fromBlocks_map]
variable (ψ e S S') in
abbrev aux_sym_7528 : Prop := AuxStruct153 (fromBlocks ψ 0 0 (-J (Fin g') R)) (fromBlocks e 0 0 1) S S'
variable (F : aux_sym_7528 ψ e S S') (F' : aux_sym_7528 ψ e₂ T T')
include F
theorem aux_sym_7528.map (f : R →+* R') : aux_sym_7528 (ψ.map f) (e.map f) (S.map f) (S'.map f) := by
  simpa [fromBlocks_map, Matrix.map_neg _ (map_neg f)] using AuxStruct153.map F f
theorem aux_lem_22763 : aux_sym_5344 T S' (A, B) * aux_sym_5344 S T' (A', B') = aux_sym_5344 T T' (A * e * A', B * B') := by
  simp [aux_eq_lem_7111, F.mul, fromBlocks_multiply]
theorem trace_eq_lem_17 : (aux_sym_5344 S S' (A, B)).trace = (A * e).trace + B.trace := by simp [aux_eq_lem_7111, F.aux_sym_79, fromBlocks_multiply, trace_eq_of_matrix_lem_6]
theorem aux_lem_14083 (a : aux_sym_3866 ψ A (-A)) (b : aux_sym_2941 B) : aux_sym_2941 (aux_sym_5344 S S' (A, B)) :=
  aux_iff_lem_1478.1 ((F.aux_decl_76 F (a.aux_sym_3452 (aux_iff_lem_1478.2 b))).trans (congrArg _ (map_neg (aux_sym_5344 S S') (A, B))))
theorem aux_iff_lem_1474 : aux_sym_5344 S S' (A, B) = aux_sym_5344 S S' (A', B) ↔ e * A * e = e * A' * e := (F.ext F).trans (by simp [fromBlocks_multiply])
end
theorem of_matrix_lem_84 {κ ι : Type} [Fintype κ] [Fintype ι] {P : Matrix κ κ ℝ} {Q : Matrix ι ι ℝ} (a : P.PosDef) (b : Q.PosDef) :
    (fromBlocks P 0 0 Q).PosDef := .of_dotProduct_mulVec_pos (a.1.fromBlocks conjTranspose_zero b.1) fun x n => by
  rw [← Sum.elim_comp_inl_inr x] at n ⊢
  simp only [fromBlocks_mulVec, star_trivial, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add,
    sumElim_dotProduct_sumElim]
  by_cases c : x ∘ Sum.inl = 0
  · exact add_pos_of_nonneg_of_pos (a.posSemidef.dotProduct_mulVec_nonneg _) (b.dotProduct_mulVec_pos fun d => n (by rw [c, show x ∘ Sum.inr = 0 from d]; simp))
  · exact add_pos_of_pos_of_nonneg (a.dotProduct_mulVec_pos c) (b.posSemidef.dotProduct_mulVec_nonneg _)
variable {D : AuxStruct54} {ρ : Fin D.n → aux_sym_5046 m ℚ} {ψ a e' e₂ : aux_sym_5046 m ℚ} {z : aux_sym_5046 m ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {e : Fin 2 → aux_sym_5046 m ℚ}
  {x x' y : aux_sym_3583 D.n ℝ} {q : ℚ} {i i' : Fin 2} {l l' : aux_sym_5046 D.n ℚ} {S T : Matrix (aux_sym_6975 g) (Fin m ⊕ aux_sym_6975 g') ℚ}
  {S' T' : Matrix (Fin m ⊕ aux_sym_6975 g') (aux_sym_6975 g) ℚ} {σ σ' : aux_sym_3628 g'}
variable (ρ z S S' σ) in
def aux_sym_323 (x : aux_sym_3583 D.n ℝ) : aux_sym_3628 g := Classical.epsilon fun τ => τ ∈ aux_sym_5808 g ∧ aux_sym_822 τ = aux_sym_5344 (aux_decl_24 S) (aux_decl_24 S') (aux_sym_3313 ρ z x, aux_sym_822 σ)
theorem matrix_le_lem_3 (d : aux_sym_9049 Y S) (d' : aux_sym_9049 Y S') : ∃ N : ℕ, 0 < N ∧ N ≤ Y * Y ∧ (∀ M : Matrix (Fin m ⊕ aux_sym_6975 g') (Fin m ⊕ aux_sym_6975 g') ℚ, Z M → Z ((N : ℚ) • (S * M * S'))) ∧
    ∀ M : AuxNs196 g ℚ, Z M → Z ((N : ℚ) • (S' * M * S)) := by
  obtain ⟨k, a, b, h⟩ := aux_iff_lem_501.1 d
  obtain ⟨k', a', b', h'⟩ := aux_iff_lem_501.1 d'
  refine ⟨k * k', Nat.mul_pos a a', Nat.mul_le_mul b b', fun M u => ?_, fun M u => ?_⟩
  · simpa [smul_smul, mul_comm] using (h.mul u).mul h'
  · simpa [smul_smul] using (h'.mul u).mul h
variable (R : aux_sym_8586 ρ ψ a z y t e X q) (V : AuxNs34 ρ ψ a e' z e y q i l) (F : aux_sym_7528 ψ e' S S') (hσ : σ ∈ aux_sym_5808 g')
include R V F hσ
theorem aux_eq_lem_8408 (hx : x ∈ aux_sym_4831 D (aux_sym_1372 l)) : aux_sym_323 ρ z S S' σ x ∈ aux_sym_5808 g ∧ aux_sym_822 (aux_sym_323 ρ z S S' σ x) = aux_sym_5344 (aux_decl_24 S) (aux_decl_24 S') (aux_sym_3313 ρ z x, aux_sym_822 σ) := by
  have G : aux_sym_7528 (aux_sym_1372 ψ) (aux_sym_1372 e') (aux_decl_24 S) (aux_decl_24 S') := F.map (Rat.castHom ℝ)
  obtain ⟨-, a1, a2, a3, -⟩ := V.mv x hx
  obtain ⟨aux_sym_8407, -, aux_sym_6691, -⟩ := (aux_lem_18853 g').1 σ hσ
  refine Classical.epsilon_spec (aux_sym_2281.MatrixTraceNs6.aux_lem_10087 ?_ ?_)
  · rw [aux_lem_22763 G, mul_assoc, a2.eq, ← mul_assoc, ← sq, a1, aux_sym_8407]
    exact (map_neg (aux_sym_5344 _ _) (aux_sym_1372 e', 1)).trans (by rw [aux_eq_lem_7111, G.aux_sym_73, G.i])
  have := (of_matrix_lem_84 (aux_sym_6886 R hx.1) aux_sym_6691).conjTranspose_mul_mul_same (B := aux_decl_24 S') fun u v c => by
    simpa [G.i] using congrArg (aux_decl_24 S *ᵥ ·) c
  rwa [aux_eq_lem_7111, ← G.q, show fromBlocks (aux_sym_1372 ψ) 0 0 (-J (Fin g') ℝ) * fromBlocks (aux_sym_3313 ρ z x) 0 0 (aux_sym_822 σ) * fromBlocks (aux_sym_1372 e') 0 0 1 =
    fromBlocks (aux_sym_1372 ψ * aux_sym_10634 ρ z x) 0 0 (aux_sym_9137 σ) * fromBlocks (aux_sym_1372 e') 0 0 1 by simp [fromBlocks_multiply, a3, aux_sym_9137], Matrix.mul_assoc,
    Matrix.mul_assoc, G.r, ← Matrix.mul_assoc]
theorem aux_sym_3836 (o : D.AuxNs199 D l ∧ l * l = 1 ∧ matrixDef_334 Y l) (d : aux_sym_9049 Y S) (d' : aux_sym_9049 Y S') (h_step_27990 : X ≤ Y) {Z₁ : Set (AuxNs196 g' ℤ)}
    (s : aux_sym_822 σ ∈ Submodule.span ℝ (matrixDef_73 '' Z₁)) (s' : ∀ A ∈ Z₁, aux_decl_777 A ≤ Y ∧ aux_sym_2941 A ∧ ∀ A' ∈ Z₁, A * A' = A' * A)
    (hB : (Y + 2) ^ (2 * (m * (1 + m) + m) + 6) ≤ B₁) : aux_sym_8690 D l (fun k => aux_sym_5344 S S' (ρ k, 0)) (aux_sym_323 ρ z S S' σ) B₁ q := by
  have p := R.pair.1
  have G : aux_sym_7528 (aux_sym_1372 ψ) (aux_sym_1372 e') (aux_decl_24 S) (aux_decl_24 S') := F.map (Rat.castHom ℝ)
  have r : ∀ v, aux_sym_74 D (fun k => aux_sym_5344 S S' (ρ k, 0)) v = aux_sym_5344 (aux_decl_24 S) (aux_decl_24 S') (aux_sym_248 ρ v, 0) := fun v => by
    rw [aux_sym_248, ← LinearMap.inl_apply (R := ℝ), map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, map_smul]; exact congrArg _ ((aux_eq_lem_14354 (Rat.castHom ℝ)).trans (by rw [Matrix.map_zero _ (map_zero _)]; rfl))
  have aux_sym_2758 : aux_sym_1372 e' * aux_sym_1372 e' = aux_sym_1372 e' := (aux_eq_lem_1740 _ _).symm.trans (congrArg aux_sym_1372 V.id.1)
  have r2 : ∀ v, aux_sym_816 l v = v → (aux_sym_74 D (fun k => aux_sym_5344 S S' (ρ k, 0)) v ^ 2).trace = (aux_sym_248 ρ v ^ 2 * aux_sym_1372 e').trace := fun v f => by
    rw [r, sq, aux_lem_22763 G, trace_eq_lem_17 G, mul_zero, trace_zero, add_zero, mul_assoc, mul_assoc, (V.aux_sym_1126 v f).eq, ← mul_assoc (aux_sym_1372 e'), aux_sym_2758,
      ← (V.aux_sym_1126 v f).eq, sq, mul_assoc]
  generalize hk : 2 * (m * (1 + m) + m) = k at hB
  have aux_sym_8407 : Y * Y * Y ≤ (Y + 2) ^ (k + 6) ∧ Y ≤ (Y + 2) ^ (k + 6) ∧ (Y * Y) ^ 2 * ((Y + 2) ^ k + Y) ≤ (Y + 2) ^ (k + 6) := by
    have u : 0 < (Y + 2) ^ k := by positivity
    have w : (Y * Y) ^ 2 ≤ (Y + 2) ^ 4 := by rw [← sq, ← pow_mul]; exact Nat.pow_le_pow_left (by omega) _
    refine ⟨le_trans (by nlinarith) (Nat.pow_le_pow_right (i := 3) (by omega) (by omega)),
      le_trans (by omega) (Nat.le_self_pow (by omega) _), (Nat.mul_le_mul w (show _ ≤ (Y + 2) ^ k * (Y + 2) ^ 2 by nlinarith)).trans_eq (by ring)⟩
  replace aux_sym_8407 := And.intro (aux_sym_8407.1.trans hB) (And.intro (aux_sym_8407.2.1.trans hB) (aux_sym_8407.2.2.trans hB))
  obtain ⟨N, n0, n1, aux_sym_6544, -⟩ := matrix_le_lem_3 d d'
  have aux_sym_3384 : ∀ j, Z (a ^ j) := fun j => by
    obtain ⟨c, u, v, w⟩ := aux_iff_lem_501.1 R.den.2.2.2.1
    rw [le_antisymm v u, Nat.cast_one, one_smul] at w
    induction j with
    | zero => exact aux_sym_7014
    | succ j ih => exact pow_succ a j ▸ ih.mul w
  let U : Set (AuxNs196 g ℤ) := {A | ∃ b ∈ Algebra.adjoin ℚ {a}, ∃ c ∈ insert 0 Z₁, aux_sym_3866 ψ b (-b) ∧ (-b * b * e').trace ≤ (X + 2) ^ k ∧
    aux_sym_7755 A = (N : ℚ) • aux_sym_5344 S S' (b, aux_sym_7755 c)}
  have re : ∀ {A b c}, aux_sym_7755 A = (N : ℚ) • aux_sym_5344 S S' (b, aux_sym_7755 c) → matrixDef_73 A = (N : ℝ) • aux_sym_5344 (aux_decl_24 S) (aux_decl_24 S') (aux_sym_1372 b, matrixDef_73 c) := fun {A b c} w => by
    have u : ∀ {g} (A : AuxNs196 g ℤ), matrixDef_73 A = aux_decl_24 (aux_sym_7755 A) := fun A => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
    rw [u, u, w]
    exact (Matrix.ext fun _ _ => Rat.cast_mul _ _ : _ = ((N : ℚ) : ℝ) • aux_decl_24 _).trans (congrArg₂ _ (Rat.cast_natCast N) (aux_eq_lem_14354 _))
  have gen : ∀ b ∈ Algebra.adjoin ℚ {a}, ∀ c ∈ insert 0 Z₁, Z b → aux_sym_3866 ψ b (-b) → (-b * b * e').trace ≤ (X + 2) ^ k →
      aux_sym_5344 (aux_decl_24 S) (aux_decl_24 S') (aux_sym_1372 b, matrixDef_73 c) ∈ Submodule.span ℝ (matrixDef_73 '' U) := fun b u c v w j o =>
    let ⟨A, h⟩ := (aux_sym_6544 _ (w.aux_sym_3452 (aux_sym_5578 c))).ex
    (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 n0.ne')).1 (Submodule.subset_span ⟨A, ⟨b, u, c, v, j, o, h⟩, re h⟩)
  have s0 : ∀ c ∈ insert 0 Z₁, aux_decl_777 c ≤ Y ∧ aux_sym_2941 (aux_sym_7755 c) ∧ ∀ c' ∈ insert 0 Z₁, c * c' = c' * c := by
    rintro c (rfl | u)
    · simp [aux_decl_777, aux_sym_2941]
    refine ⟨(s' c u).1, ?_, Set.forall_mem_insert.2 ⟨by simp, (s' c u).2.2⟩⟩
    rw [aux_sym_2941, ← map_J _ (Int.castRingHom ℚ), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _),
      (s' c u).2.1, Matrix.map_zero _ (map_zero _)]
  refine ⟨⟨o.1, o.2.1, aux_lem_17863 o.2.2 aux_sym_8407.2.1, fun j => aux_lem_17863 (of_matrix_lem_57 (of_matrix_lem_57 d (of_matrix_lem_24 (aux_lem_17863 (R.den.1 j) h_step_27990) fun _ _ => zero_mem _)) d')
    aux_sym_8407.1, R.aux_sym_752.1⟩, fun v v' f f' => ⟨r v ▸ aux_lem_14083 G (aux_lem_18653 p v) (by simp [aux_sym_2941]), ?_⟩, ⟨aux_sym_5344 (aux_decl_24 S) (aux_decl_24 S') (z, aux_sym_822 σ), U, ?_, ?_,
      fun x hx => ⟨(aux_eq_lem_8408 R V F hσ hx).1, by rw [(aux_eq_lem_8408 R V F hσ hx).2, r, ← map_smul, ← map_add]; simp [aux_sym_3313]⟩⟩, fun x hx v f =>
    ⟨fun u => (r2 v f).trans ((V.mv x hx).2.2.2.2 v u f), fun u => ?_⟩⟩
  · rw [r, r, r, aux_lem_22763 G, aux_lem_22763 G, ← map_sub, Prod.mk_sub_mk, sub_self, aux_iff_lem_1474 G, aux_eq_lem_3010 p, (V.aux_sym_1126 v f).eq, (V.aux_sym_1126 v' f').eq,
      mul_assoc _ (aux_sym_248 ρ v), mul_assoc _ (aux_sym_248 ρ v'), ← mul_sub, ← mul_assoc, aux_sym_2758]
  · rw [← Prod.fst_add_snd (z, aux_sym_822 σ), map_add]
    refine add_mem ((Submodule.span_le (p := .comap (aux_sym_5344 (aux_decl_24 S) (aux_decl_24 S') ∘ₗ .inl ℝ _ _) (.span ℝ (matrixDef_73 '' U)))).2 ?_ (aux_decl_120 R))
      ((Submodule.span_le (p := .comap (aux_sym_5344 (aux_decl_24 S) (aux_decl_24 S') ∘ₗ .inr ℝ _ _) (.span ℝ (matrixDef_73 '' U)))).2 ?_ s)
    · rintro _ ⟨j, u, v, rfl⟩
      have := gen (a ^ j) (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) j) 0 (.inl rfl) (aux_sym_3384 j)
        (v.neg_pow a ▸ (aux_iff_lem_1478.2 p.cm.2.2.1).pow j) (v.neg_pow a ▸ hk ▸ aux_le_lem_928 R V u)
      rwa [aux_eq_lem_6269, map_pow, show matrixDef_73 (0 : AuxNs196 g' ℤ) = 0 from Matrix.map_zero _ Int.cast_zero] at this
    · rintro _ ⟨c, u, rfl⟩
      have := gen 0 (zero_mem _) c (.inr u) (fun _ _ => zero_mem _) (by simp [aux_sym_3866]) (by simp; positivity)
      rwa [aux_eq_lem_6269, map_zero] at this
  · rintro A ⟨b, u, c, v, j, o, h⟩
    have be := aux_sym_6257 V.id.2.2.1.symm u
    have sp := aux_lem_14083 F j (s0 c v).2.1
    refine ⟨Int.cast_le (R := ℚ).1 ?_, aux_injective_lem_79 ?_, ?_, fun v f => ?_⟩
    · have w : (-aux_sym_7755 c * aux_sym_7755 c).trace ≤ Y := by
        rw [← trace_eq_lem_59 (aux_iff_lem_1478.2 (s0 c v).2.1), eq_of_ring_hom_lem_84, eq_intCast]; exact_mod_cast (s0 c v).1
      rw [← eq_intCast (Int.castRingHom ℚ), ← eq_of_ring_hom_lem_84, show A.map _ = _ from h, aux_eq_lem_3541, trace_eq_lem_59 (aux_iff_lem_1478.2 sp), ← map_neg, Prod.neg_mk,
        aux_lem_22763 F, trace_eq_lem_17 F, mul_assoc (-b), be, ← mul_assoc, mul_assoc _ e', V.id.1]
      refine (mul_le_mul_of_nonneg_left (add_le_add o w) (sq_nonneg _)).trans ?_
      exact_mod_cast (Nat.mul_le_mul (Nat.pow_le_pow_left n1 2) (Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) k) Y)).trans aux_sym_8407.2.2
    · rw [aux_sym_7755, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, map_J, transpose_map, show A.map _ = _ from h, transpose_smul,
        smul_mul_assoc, mul_smul_comm, ← smul_add, sp, smul_zero, aux_sym_7755, Matrix.map_zero _ (map_zero _)]
    · rintro A' ⟨b', u', c', v', -, -, h'⟩
      refine aux_injective_lem_79 (Matrix.map_mul.trans (.trans ?_ Matrix.map_mul.symm))
      rw [show A.map _ = _ from h, show A'.map _ = _ from h', smul_mul_smul_comm, smul_mul_smul_comm, aux_lem_22763 F, aux_lem_22763 F, ← Matrix.map_mul,
        ← Matrix.map_mul, (s0 c v).2.2 c' v', ← be, ← aux_sym_6257 V.id.2.2.1.symm u', mul_assoc, mul_assoc,
        aux_sym_6257 (aux_sym_6257 rfl u).symm u']
    have : Commute (aux_sym_1372 b) (aux_sym_248 ρ v) := Commute.sum_right _ _ _ fun k _ => Commute.smul_right
      (Commute.map (aux_sym_6257 (p.lie k k).2.2.symm u).symm aux_sym_8297) _
    rw [re h, r, smul_mul_assoc, mul_smul_comm, aux_lem_22763 G, aux_lem_22763 G, mul_zero, zero_mul, (V.aux_sym_1126 v f).eq, ← aux_eq_lem_1740, ← be, aux_eq_lem_1740,
      mul_assoc, mul_assoc, this.eq]
  have c : Commute (aux_sym_248 ρ v) (aux_sym_248 ρ x) := (sub_eq_zero.1 ((aux_eq_lem_3010 p x v).symm.trans (by rw [u, aux_eq_lem_11820, map_zero]))).symm
  have := aux_decl_365 (aux_sym_6886 R hx.1) (aux_sym_6886 R hx.1) (aux_lem_6290 p (aux_lem_7826 p v) c).eq (aux_lem_18653 p v) aux_sym_2758 V.id.2.1.r ((V.mv x hx).2.2.1.smul_right _).exp_right
  have w := aux_sym_1026 R hx.1 v
  rw [L.aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, u, mulVec_zero, smul_zero, add_zero] at w
  rw [neg_mul, neg_mul, trace_neg, trace_neg] at this
  rw [r2 v f, sq]
  exact (this.trans w).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h_step_27990.trans aux_sym_8407.2.1)) (aux_sym_7990.aux_le_lem_9115 hx.1 v))
theorem aux_lem_19258 (V' : AuxNs34 ρ ψ a e₂ z e y q i' l') (F' : aux_sym_7528 ψ e₂ T T') (hσ' : σ' ∈ aux_sym_5808 g') (hx : x ∈ aux_sym_4831 D (aux_sym_1372 l)) (hx' : x' ∈ aux_sym_4831 D (aux_sym_1372 l'))
    (d : aux_sym_9049 Y T) (d' : aux_sym_9049 Y S') {φ φ' φ''} (b : aux_sym_9049 Y φ) (o : φ' * φ = fromBlocks e' 0 0 1) (u : fromBlocks e₂ 0 0 1 * φ = φ)
    (v : φ * fromBlocks e' 0 0 1 = φ) (c : aux_decl_24 φ * fromBlocks (aux_sym_3313 ρ z x) 0 0 (aux_sym_822 σ) = fromBlocks (aux_sym_3313 ρ z x') 0 0 (aux_sym_822 σ') * aux_decl_24 φ)
    (j : aux_sym_3866 (fromBlocks ψ 0 0 (-J (Fin g') ℚ)) φ φ'') (w : (φ'' * φ).trace ≤ Y) (hB : (Y + 2) ^ 3 ≤ B₁) :
    AuxNs2893 B₁ (aux_sym_323 ρ z S S' σ x) (aux_sym_323 ρ z T T' σ' x') (T * φ * S') := by
  refine ⟨(isUnit_det_of_left_inverse (B := S * φ' * T') (by rw [F'.mul, mul_assoc φ', u, o, F.aux_sym_73, F.i])).ne_zero,
    aux_lem_17863 (of_matrix_lem_57 (of_matrix_lem_57 d b) d') (le_trans (by nlinarith) hB), ?_, ?_⟩
  · rw [F.aux_decl_777 F' j, mul_assoc φ'', u, mul_assoc, v]
    exact w.trans (Nat.cast_le.2 ((le_trans (by omega) (Nat.le_self_pow (by omega) _)).trans hB))
  rw [(aux_eq_lem_8408 R V F hσ hx).2, (aux_eq_lem_8408 R V' F' hσ' hx').2, aux_eq_lem_7111, aux_eq_lem_7111, show toR (T * φ * S') = aux_decl_24 T * aux_decl_24 φ * aux_decl_24 S' by
    rw [← Matrix.map_mul, ← Matrix.map_mul]; rfl, (AuxStruct153.map F _).mul, (AuxStruct153.map F' _).mul, ← Matrix.map_mul (L := φ), v, c,
    mul_assoc _ _ (aux_decl_24 φ), ← Matrix.map_mul, u]

end aux_sym_6671.aux_sym_6529.AuxNs5441
