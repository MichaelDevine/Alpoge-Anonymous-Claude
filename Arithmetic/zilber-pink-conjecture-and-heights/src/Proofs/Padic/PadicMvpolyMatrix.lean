import Proofs.Matrix.MatrixTraceSubmoduleMem3
import Proofs.Matrix.MatrixSubmoduleLinearMapIff16
import Proofs.Matrix.MatrixEq12
import Proofs.Matrix.MatrixRingHomSubgroup5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.aux_sym_9917
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_4958 W Ab Filter Topology PadicInt
open AuxNs2111.M hiding aux_eq_lem_10227 aux_eq_lem_2050
open aux_sym_9078 (AuxNs196 aux_sym_345 aux_sym_822)
open AuxNs2111 (aux_sym_5908 aux_sym_7954 aux_decl_331)
open E (AuxStruct297)
open aux_sym_2902.AuxNs2056 (aux_sym_74 eq_of_ring_hom_lem_126)

variable {n g l : ℕ} [hl : Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev aux_sym_235 (G X : Matrix ι ι ℚ_[l]) : Prop := Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (G ^ l ^ k - 1)) atTop (𝓝 X)
theorem aux_sym_7933 (k : ℕ) : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)
theorem aux_sym_6612 : Tendsto (fun k : ℕ => ((l : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hl.out.one_lt)).inv_tendsto_atTop
theorem tendsto_nhds_of_matrix_lem_7 {f : ℕ → Matrix ι ι ℚ_[l]} {X} (h : Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (f k - 1)) atTop (𝓝 X)) :
    Tendsto f atTop (𝓝 1) := by
  simpa only [smul_inv_smul₀ (aux_sym_7933 _), sub_add_cancel, zero_smul, zero_add] using
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (l : ℚ_[l])) Padic.norm_p_lt_one).smul h).add_const 1
theorem aux_sym_3390 {G X : aux_sym_5046 n ℚ_[l]} {b Λ : Matrix ι ι ℚ_[l]} (p : aux_sym_235 G X) (q : aux_sym_235 b Λ) (r : aux_sym_3583 n ℚ_[l] →ₗ[ℚ_[l]] Matrix ι ι ℚ_[l])
    {W : aux_sym_10453 n ℚ_[l]} (k : ∀ x ∈ W, G *ᵥ x ∈ W ∧ b * r x = r (G *ᵥ x) * b) : ∀ x ∈ W, Λ * r x - r x * Λ = r (X *ᵥ x) := fun x m => by
  have e : ∀ j, G ^ j *ᵥ x ∈ W ∧ b ^ j * r x = r (G ^ j *ᵥ x) * b ^ j := fun j => by
    induction j with
    | zero => simpa using m
    | succ j h =>
      rw [pow_succ', pow_succ', ← mulVec_mulVec]
      exact ⟨(k _ h.1).1, by rw [mul_assoc, h.2, ← mul_assoc, (k _ h.1).2, mul_assoc]⟩
  refine (tendsto_nhds_unique ((q.mul_const _).sub (q.const_mul _)) (((((r ∘ₗ (mulVecBilin ℚ_[l] ℚ_[l]).flip x
    ).continuous_of_finiteDimensional.tendsto X).comp p).mul (tendsto_nhds_of_matrix_lem_7 q)).congr fun j => ?_)).trans (mul_one _)
  change r (_ *ᵥ x) * _ = _
  rw [smul_mulVec, sub_mulVec, one_mulVec, map_smul, map_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul,
    ← (e _).2]
  congr 1; noncomm_ring

variable {D : AuxStruct54} {C : D.AuxNs171} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ} {τ : aux_sym_9078.aux_sym_3628 g} {σ : aux_sym_5908} {a : aux_sym_5046 D.n ℤ_[l]}
  {b : AuxNs196 g ℤ_[l]} {k : AuxStruct297} (P : aux_sym_360 l)
theorem aux_sym_6162 {G : aux_sym_5046 D.n ℚ_[l]} {b Λ : AuxNs196 g ℚ_[l]} {x} (p : aux_sym_235 G (ad D.L _ x)) (q : aux_sym_235 b Λ) (k : ∀ z ∈ aux_sym_13 U, G.map P.j *ᵥ z ∈ aux_sym_13 U ∧
    b.map P.j * aux_sym_6249 ρ ℂ z = aux_sym_6249 ρ ℂ (G.map P.j *ᵥ z) * b.map P.j) :
    ∀ z ∈ aux_sym_13 U, Λ.map P.j * aux_sym_6249 ρ ℂ z - aux_sym_6249 ρ ℂ z * Λ.map P.j = aux_sym_6249 ρ ℂ (ad D.L ℂ (P.j ∘ x) *ᵥ z) :=
  complex_eq_of_ring_hom_lem_15 P.j fun z m => aux_sym_3390 p q (aux_sym_6249 ρ _) (W := aux_decl_11 P.j (aux_sym_13 U)) (fun z m => ⟨mem_of_submodule_ring_hom_lem_2 (aux_eq_lem_2050 _ _ _) (k _ m).1,
    Matrix.map_injective P.j.injective (by
      simp only [Matrix.map_mul, eq_of_ring_hom_lem_241, aux_eq_lem_2050]; exact (k _ m).2)⟩) _ (mem_of_submodule_ring_hom_lem_2 (eq_of_ring_hom_complex_lem_105 _ z) (aux_sym_4536 m))
theorem aux_lem_12815 {u : ℕ → aux_sym_5046 D.n ℤ} (r : ∀ j, aux_sym_3555 j a = aux_sym_8374 _ (u (l ^ j))) : AuxNs6770 u (aux_decl_331 a) :=
  fun j => (norm_iff_lem_11 (b := aux_decl_54 _)).2 ((r j).trans (aux_eq_lem_4113 _).symm)
theorem aux_sym_1323 : aux_decl_331 (1 : aux_sym_5046 n ℤ_[l]) = 1 := Matrix.map_one _ rfl rfl
theorem aux_sym_2322 (aux_sym_6360 : auxDef_13449) (m : aux_sym_7954 C σ y y a) (s : σ ∈ aux_sym_2949 k) (o : aux_sym_3555 2 a = aux_sym_3555 2 1) : ∃ x, aux_sym_235 (aux_decl_331 a) (ad D.L _ x) ∧
    aux_decl_331 a ∈ Algebra.adjoin ℚ_[l] {ad D.L _ x} ∧ P.j ∘ x ∈ aux_sym_284 C k y P := by
  obtain ⟨A, h⟩ := (aux_sym_6360 l _ P.j).1 (aux_decl_331 a) (aux_sym_1323 (n := D.n) (l := l) ▸ norm_iff_lem_11.2 o)
  obtain ⟨h1, -, h2⟩ := (aux_sym_6360 l _ P.j).2.1 _ _ h
  obtain ⟨x, rfl⟩ := eq_of_matrix_lem_467 D.mem fun x => (aux_sym_3390 h2 h2 (aux_sym_5248 D.L _) (W := ⊤)
    (fun x _ => ⟨trivial, aux_lem_29620 Coe.ringHom (aux_lem_3959 m).2 x⟩) x trivial).symm
  obtain ⟨w, m, r⟩ := mk_iff.1 m
  exact ⟨x, h2, h1 ▸ Algebra.self_mem_adjoin_singleton _ _, Submodule.subset_span ⟨w, _, x, ⟨σ, s, m⟩, aux_lem_12815 r, h, rfl⟩⟩
variable (l) in
theorem deep (fin : AuxNs5964.auxDef_5734) (i : C.AuxStruct101 k y) : ∃ E : AuxStruct297, FiniteDimensional ℚ E ∧ ∀ σ ∈ aux_sym_2949 E, ∀ a : aux_sym_5046 D.n ℤ_[l], aux_sym_7954 C σ y y a →
    aux_sym_3555 2 a = aux_sym_3555 2 1 := (fin D C k y i _ aux_decl_188).2.imp fun _ h => ⟨h.1, fun σ s _ m => m.elim fun w q =>
      (aux_lem_22748 m q.1 aux_decl_188 dvd_rfl (h.2 σ w s q.1)).trans ((map_one _).trans (map_one _).symm)⟩
theorem aux_sym_5170 (aux_sym_6360 : auxDef_13449) : aux_sym_2639.aux_decl_27 l C k y ≤ aux_decl_11 P.j (Submodule.span ℂ
    {b | ∃ ω ∈ aux_sym_6671.W.auxDef_2239 D, ∃ a ∈ aux_sym_284 C k y P, b = ω.map (Rat.castHom ℂ) *ᵥ a}) := Submodule.span_le.2 (by
  rintro _ ⟨ω, o, u, G, x, ⟨σ, s, m⟩, t, ⟨N, aux_sym_3759, h⟩, rfl⟩
  refine Submodule.subset_span ⟨ω, o, _, ?_, (aux_eq_lem_2050 _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_ratCast P.j _))⟩
  obtain ⟨a, r⟩ := aux_eq_lem_16374 (p := l) m
  obtain rfl : G = aux_decl_331 a := tendsto_nhds_unique t (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => (norm_sub_rev _ _).trans_le (aux_lem_12815 r k i j)) aux_sym_6612))
  have aux_sym_9569 : ∀ M, aux_sym_7954 C (σ ^ (M + 1)) y y (a ^ (M + 1)) := fun M => by
    induction M with
    | zero => rw [zero_add, pow_one, pow_one]; exact mk_iff.2 ⟨u, m, r⟩
    | succ M h => rw [pow_succ σ, pow_succ a]; exact aux_lem_581 (mk_iff.2 ⟨u, m, r⟩) h
  have h_step_31521 : ∀ M, aux_decl_331 (a ^ M) = aux_decl_331 a ^ M := map_pow (Coe.ringHom (p := l)).mapMatrix a
  obtain ⟨j, e⟩ := (eventually_all.2 fun i => eventually_all.2 fun i' => (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pi_nhds.1
    (tendsto_pi_nhds.1 (tendsto_nhds_of_matrix_lem_7 h) i) i')).eventually_le_const (inv_pos.2 (pow_pos (Nat.cast_pos.2 hl.out.pos) 2))).exists
  obtain ⟨M, aux_sym_8077⟩ := Nat.exists_eq_add_one.2 (Nat.mul_pos aux_sym_3759 (aux_decl_188 (p := l) (j := j)))
  obtain ⟨z, aux_sym_7014, -, aux_sym_619⟩ := aux_sym_2322 P aux_sym_6360 (aux_sym_9569 M) (pow_mem (show σ ∈ aux_sym_2949 k from s) _) (norm_iff_lem_11.1 (by rwa [h_step_31521, aux_sym_1323, ← aux_sym_8077]))
  obtain rfl : z = (l : ℚ_[l]) ^ j • x := aux_injective_lem_139 D.mem ((tendsto_nhds_unique aux_sym_7014 (((h.comp (tendsto_add_atTop_nat j)).const_smul
    ((l : ℚ_[l]) ^ j)).congr fun i => by
      rw [Function.comp, h_step_31521, ← aux_sym_8077, ← pow_mul, smul_smul, pow_add, pow_add, _root_.mul_inv_rev, mul_inv_cancel_left₀ (aux_sym_7933 j),
        mul_comm (l ^ i), mul_assoc])).trans (aux_sym_8511 _ _).symm)
  exact ((aux_decl_11 P.j _).smul_mem_iff (x := x) (aux_sym_7933 j)).1 (mem_of_submodule_ring_hom_lem_2 rfl aux_sym_619))
open MvPolynomial in
theorem aux_sym_9449 {S : aux_sym_10109} (aux_sym_6360 : auxDef_13449) (pl : auxDef_6416) (fin : AuxNs5964.auxDef_5734) (ht : AuxNs2521.mvpolySubmoduleComplexDef_9 S) (i : (S.C D).AuxStruct101 k y) :
    ∀ W ≤ aux_sym_13 (D.aux_sym_1508 (D.aux_decl_364 y)), (∀ a ∈ aux_sym_284 (S.C D) k y P, ∀ w ∈ W, ad D.L ℂ a *ᵥ w ∈ W) → ∀ t : aux_sym_5908, ∃ s : List (aux_sym_5046 D.n ℂ),
      (∀ A ∈ s, ∃ Z ∈ aux_sym_13 (D.aux_decl_364 y), ad D.L ℂ Z ^ 3 = 0 ∧ A = D.e2 Z) ∧
        ∀ w, t ∘ w ∈ W → t ∘ ((s.prod * aux_decl_427 D.L (aux_sym_135 y) * s.prod⁻¹) *ᵥ w) ∈ W := fun W le st t => by
  obtain ⟨E, aux_sym_9634, dp⟩ := deep l fin i
  have := i.2.1
  obtain ⟨v, aux_sym_6589⟩ := (pl l).2 P t.symm
  obtain ⟨s, Z, G, aux_sym_7014, rfl, aux_sym_619⟩ := ht D y (k ⊔ E) ⟨i.1, inferInstance, le_sup_left (a := k) i.2.2.1,
    fun a b => le_sup_left (a := k) (i.2.2.2 a b)⟩ l v
  refine ⟨_, List.forall_mem_ofFn_iff.2 fun j => ⟨Z j, Submodule.span_le.2 (Set.image_subset_iff.2 fun _ => aux_sym_3800.2) (aux_sym_7014 j).1,
    (aux_sym_7014 j).2, rfl⟩, fun w m => ?_⟩
  generalize (List.ofFn fun i => D.e2 (Z i)).prod = G at *
  obtain ⟨f, e⟩ := LinearMap.exists_extend (LinearMap.id (R := ℚ) (M := D.aux_sym_1508 (D.aux_decl_364 y)))
  let A := LinearMap.toMatrix' ((D.aux_sym_1508 (D.aux_decl_364 y)).subtype ∘ₗ f)
  have A1 : ∀ x, A *ᵥ x = f x := fun x => LinearMap.toMatrix'_mulVec _ x
  have A2 : A.map (Rat.castHom ℂ) *ᵥ w = w := aux_lem_4604 (W := LinearMap.eqLocus (mulVecLin _) .id) (fun x p => by
    change A.map _ *ᵥ _ = aux_sym_135 _
    rw [complex_eq_lem_441]
    exact (aux_eq_lem_2050 (Rat.castHom ℂ) A x).symm.trans (congrArg _ ((A1 x).trans (congrArg Subtype.val (LinearMap.congr_fun e ⟨x, p⟩)))))
      (aux_sym_4960 t.symm w ▸ mem_of_ring_hom_complex_lem_6 t.symm (le m))
  have k : ∀ z : ℂ, z ≠ 0 → (G * (1 + (z - 1) • D.aux_sym_68 y + (z⁻¹ - 1) • D.pm y) * G⁻¹) *ᵥ w ∈ aux_decl_11 (t : ℂ →+* ℂ) W := fun z z0 =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ p => by
      have ev : ∀ M : aux_sym_5046 D.n ℂ, φ (M *ᵥ w) = ∑ q : Fin D.n × Fin D.n, φ (Pi.single q.1 1) * w q.2 * M q.1 q.2 := fun M => by
        rw [pi_eq_sum_univ' (M *ᵥ w), map_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      have aux_sym_6025 : ∀ M : aux_sym_5046 D.n ℂ, eval (fun q => (M * A.map (Rat.castHom ℂ)) q.1 q.2)
          (∑ q : Fin D.n × Fin D.n, MvPolynomial.C (φ (Pi.single q.1 1) * w q.2) * X q) = φ (M *ᵥ w) := fun M => by
        simp only [map_sum, eval_mul, eval_C, eval_X]
        rw [← ev, ← mulVec_mulVec, A2]
      refine (aux_sym_6025 _).symm.trans (aux_sym_619 A _ (fun x => A1 x ▸ (f x).2) (fun σ u s mu => ?_) z z0)
      obtain ⟨a, r⟩ := aux_eq_lem_16374 (p := l) mu
      have aux_sym_9440 := mk_iff.2 ⟨u, mu, r⟩
      obtain ⟨x, -, x1, aux_sym_9368⟩ := aux_sym_2322 P aux_sym_6360 aux_sym_9440 (k := k) (fun c p => s c (le_sup_left (a := k) p)) (dp σ (fun c p => s c (le_sup_right (a := k) p)) a aux_sym_9440)
      have o : φ (((aux_decl_331 a).map P.j).map t.symm *ᵥ w) = 0 := (Submodule.mem_dualAnnihilator φ).1 p _ (mem_of_submodule_ring_hom_lem_2
        ((aux_eq_lem_2050 _ _ _).trans (congrArg (· *ᵥ (t ∘ w)) (Matrix.ext fun _ _ => t.apply_symm_apply _))) (aux_sym_472 (s := {ad D.L ℂ (P.j ∘ x)})
          (fun _ e => e ▸ st _ aux_sym_9368) (aux_mem_lem_1247 P.j (fun _ e => e ▸ Algebra.subset_adjoin (aux_eq_lem_10227 _ x)) x1) _ m))
      refine squeeze_zero (fun _ => v.ν.nonneg _) (fun j => ?_) (mul_zero (∑ q : Fin D.n × Fin D.n, v.ν (φ (Pi.single q.1 1) * w q.2)) ▸
        (aux_sym_6612 (l := l)).const_mul _)
      rw [show (fun q : Fin D.n × Fin D.n => ((aux_sym_7836.aux_sym_3395 (u (l ^ j)) * A) q.1 q.2 : ℂ)) = fun q => ((u (l ^ j)).map (Int.cast : ℤ → ℂ) *
        A.map (Rat.castHom ℂ)) q.1 q.2 from funext fun q => by simp [mul_apply, aux_sym_7836.aux_sym_3395], aux_sym_6025, ← v.ν.map_neg, ← zero_sub, ← o, ← map_sub,
        ← sub_mulVec, ev, Finset.sum_mul]
      refine (v.ν.sum_le _ _).trans (Finset.sum_le_sum fun q _ => (map_mul v.ν _ _).trans_le (mul_le_mul_of_nonneg_left
        (.trans (le_of_eq ?_) (aux_lem_12815 r j q.1 q.2)) (v.ν.nonneg _)))
      rw [← aux_sym_6589, map_sub, map_sub, map_intCast, map_intCast]; rfl
  refine Set.mem_of_eq_of_mem (congrArg (t ∘ ·) ?_) ((aux_decl_11 (t : ℂ →+* ℂ) W).smul_mem (2 / 3) (sub_mem (k 2⁻¹ (by simp)) (k 2 (by simp))))
  rw [← sub_mulVec, ← smul_mulVec, ← sub_mul, ← mul_sub, ← smul_mul_assoc, ← mul_smul_comm, aux_eq_lem_15987, aux_eq_lem_16556, complexDef_523, complexDef_267]
  congr 3
  module

omit hl in
theorem aux_sym_5205 {c : AuxNs196 g ℂ} (h : ∀ A : AuxNs196 g ℚ, aux_sym_9078.aux_sym_2941 A → Commute ((Rat.castHom ℂ).mapMatrix A) c) : ∃ r : ℂ, c = r • 1 := by
  have k : ∀ S : AuxNs196 g ℚ, Sᵀ = S → Commute ((Rat.castHom ℂ).mapMatrix S) c := fun S e => by
    have := ((h (S * J _ ℚ) (by rw [aux_sym_9078.aux_sym_2941, transpose_mul, e, J_transpose]; noncomm_ring)).mul_left (h _ aux_sym_2902.AuxNs2056.aux_lem_30949)).neg_left
    rwa [← map_mul, ← map_neg, mul_assoc, J_squared, mul_neg, neg_neg, mul_one] at this
  obtain ⟨r, e⟩ := mem_range_scalar_of_commute_single (M := c) fun i j d => by
    have := (k _ (transpose_single i i 1)).mul_left (k (single i j 1 + single j i 1) (by
      rw [transpose_add, transpose_single, transpose_single, add_comm]))
    rwa [← map_mul, mul_add, single_mul_single_same, single_mul_single_of_ne _ _ _ _ d, add_zero, mul_one, RingHom.mapMatrix_apply,
      map_single, map_one] at this
  exact ⟨r, by rw [← e, smul_one_eq_diagonal, scalar_apply]⟩
variable {π : aux_sym_9078.aux_sym_3628 g → aux_sym_3583 D.n ℝ} (s : aux_sym_2902.linearMapSumDef_7 D ρ π)
include s
open aux_sym_2902 aux_sym_2902.AuxStruct26 in
theorem complex_eq_lem_646 (hk : aux_sym_7685) (aux_sym_6886 : aux_sym_2902.aux_sym_4958) (sk : auxDef_5028) (z : σ (C.ζ 3) = C.ζ 3) {v} (m : aux_sym_9078.AuxNs1714 σ τ τ v) (c : aux_sym_9078.AuxNs1940 3 (v 3) 1)
    (hb : ∀ j, aux_sym_5923 j b = aux_sym_9078.aux_sym_7320.aux_sym_3555 _ (v (l ^ j))) : ∃ a : aux_sym_5046 D.n ℤ_[l], aux_sym_7954 C σ (π τ) (π τ) a ∧
      ∀ x, b.map (aux_sym_4731 P) * aux_sym_6249 ρ ℂ x = aux_sym_6249 ρ ℂ (a.map (aux_sym_4731 P) *ᵥ x) * b.map (aux_sym_4731 P) := by
  obtain ⟨T, t1, t2⟩ := sk g D ρ π s
  obtain ⟨w, aux_sym_4542, hw⟩ := t2 σ τ τ v m c
  obtain ⟨y', u, mu, aux_sym_10939⟩ := (C.ex 3 σ three_pos dvd_rfl z).1 _ (T.wf _ _ _ _ aux_sym_4542).1
  have o : ∀ x : aux_sym_3583 D.n ℝ, aux_sym_4062 (1 : aux_sym_5046 D.n ℚ) *ᵥ x = x := fun x => by rw [aux_eq_lem_4667, one_mulVec]
  obtain ⟨β, aux_sym_8407, aux_sym_6691, aux_sym_5404, -⟩ := hk D D (auxDef_13783 C) T σ 1 _ y' (π τ) u w (aux_sym_6886 g D ρ π s T t1 D C) ⟨by simp, rfl, fun x => by simp,
    fun x p => Set.mem_of_eq_of_mem (o x) p⟩ mu (by rwa [o])
  obtain ⟨u', p, -⟩ := (aux_lem_419 D (auxDef_13783 C) _ _ _ _ mu).1
  obtain ⟨w', q, -⟩ := (aux_lem_419 D T _ _ _ _ aux_sym_4542).1
  have aux_sym_1945 : AuxNs6696 u := fun N N' a b => (p.aux_sym_6375 N N' a b).1
  have aux_sym_4323 : AuxNs6696 w := fun N N' a b => (q.aux_sym_6375 N N' a b).1
  have aux_sym_6253 : aux_sym_41 u * aux_sym_41 u' = 1 := (aux_eq_lem_308 _ _).symm.trans ((aux_sym_3133 fun N a => (p.inv N a).2).trans aux_lem_25729)
  have aux_sym_5892 : aux_sym_41 w * aux_sym_41 w' = 1 := (aux_eq_lem_308 _ _).symm.trans ((aux_sym_3133 fun N a => (q.inv N a).2).trans aux_lem_25729)
  rw [aux_iff_lem_888 aux_sym_1945 aux_sym_4323, aux_sym_2902.aux_eq_lem_885, mul_one] at aux_sym_6691
  obtain ⟨β', i, i'⟩ := aux_lem_26548 aux_sym_8407.1 aux_sym_8407.2.1
  obtain ⟨B, rfl⟩ := aux_eq_lem_8362 (β := β) (aux_sym_4323.mul fun N N' a b => (p.aux_sym_6375 N N' a b).2) (by rw [aux_eq_lem_308, aux_sym_6691, mul_assoc, aux_sym_6253, mul_one])
  obtain ⟨B', rfl⟩ := aux_eq_lem_8362 (β := β') (aux_sym_1945.mul fun N N' a b => (q.aux_sym_6375 N N' a b).2) (by
    rw [aux_eq_lem_308, ← mul_one (aux_sym_2902.aux_sym_7848 β'), ← aux_sym_5892, aux_sym_6691, ← mul_assoc, ← mul_assoc, ← aux_sym_2902.aux_eq_lem_11842, i', aux_sym_2902.aux_eq_lem_885, one_mul])
  have gg : B * B' = 1 := aux_lem_3805 ((aux_eq_lem_7136 _ _).trans (i.trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm))
  have cg := (aux_iff_lem_1224 ((AuxNs6696.const B).mul aux_sym_1945) aux_sym_4323).2 (by rw [aux_eq_lem_308, aux_lem_10617, aux_sym_6691])
  have ac : aux_sym_47 ⟨B, B', gg, mul_eq_one_comm.1 gg⟩ = (aux_sym_4062 (aux_sym_3395 B)).mulVec := funext fun x => congrArg (· *ᵥ x)
    (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)
  have mk := ((aux_lem_419 D (auxDef_13783 C) _ _ _ _ mu).2.2.1 ⟨B, B', gg, mul_eq_one_comm.1 gg⟩ (((aux_lem_8125 D 3).1 _).2 ⟨⟨fun x => aux_lem_3805 (by
    rw [aux_eq_lem_7136, aux_eq_lem_7136, aux_eq_lem_12811, aux_eq_lem_12811, aux_eq_lem_11509]; exact aux_sym_8407.2.2.1 _), ac ▸ (aux_lem_290 D D _ aux_sym_8407).1⟩, aux_lem_30736 (aux_lem_4726
      (by simpa only [mul_one] using aux_lem_7282 B aux_sym_10939))
      (aux_lem_30736 (cg 3 three_pos) (T.wf _ _ _ _ aux_sym_4542).2.2.1)⟩)).1
  rw [ac, ← aux_sym_5404] at mk
  obtain ⟨a, r⟩ := aux_eq_lem_16374 (p := l) (C := C) mk
  refine ⟨a, mk_iff.2 ⟨_, mk, r⟩, fun x => ?_⟩
  obtain ⟨E, e1, e2⟩ := aux_sym_5846 (U := ⊤) (ρ := ρ) (m := 1) fun a _ => ((s.2.2.1 _).1 ⟨a, rfl⟩).imp fun _ e => by rw [e, Nat.cast_one, one_smul]
  simp only [Nat.cast_one, one_smul] at e1 e2
  have aux_sym_5862 : ∀ x : aux_sym_3583 D.n ℂ, x ∈ aux_sym_13 ⊤ := fun x => aux_lem_3956.2 fun _ => trivial
  rw [← e2 _ (aux_sym_5862 _), ← e2 _ (aux_sym_5862 _)]
  refine (complex_iff_of_submodule_lem (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ (b.map (aux_sym_4731 P)) ∘ₗ aux_sym_74 ℂ E) (LinearMap.mulRight ℂ (b.map (aux_sym_4731 P)) ∘ₗ
    aux_sym_74 ℂ E ∘ₗ (a.map (aux_sym_4731 P)).mulVecLin))).2 (fun x _ => ?_) (aux_sym_5862 x)
  have e : b * aux_sym_74 _ E (aux_sym_10120 _ x) = aux_sym_74 _ E (a *ᵥ aux_sym_10120 _ x) * b := aux_eq_lem_9015 fun j => by
    have := aux_sym_9078.aux_sym_7320.aux_iff_lem_503.1 (hw _ (aux_decl_188 (p := l) (j := j)) x _ _ (e1 _ trivial) (e1 _ trivial))
    have r₀ : ∀ x, aux_sym_5923 j (aux_sym_74 _ E x) = aux_sym_74 _ E (toZModPow (p := l) j ∘ x) := fun x => eq_of_ring_hom_lem_126 _ x
    have r' : ∀ x, aux_sym_9078.aux_sym_7320.aux_sym_3555 (l ^ j) (aux_sym_74 _ E x) = aux_sym_74 _ E (aux_sym_10120 _ x) := fun x => eq_of_ring_hom_lem_126 _ x
    simp only [map_mul, r₀, r', hb, eq_of_ring_hom_lem_51] at this ⊢
    rwa [Ab.aux_sym_27 ((r j).trans (aux_lem_1067.1 (cg _ aux_decl_188)))]
  change b.map (aux_sym_4731 P) * aux_sym_74 ℂ E _ = aux_sym_74 ℂ E (_ *ᵥ _) * b.map (aux_sym_4731 P)
  rw [complex_eq_lem_216, ← eq_of_ring_hom_lem_51 (aux_sym_4731 P), ← eq_of_ring_hom_lem_126, ← eq_of_ring_hom_lem_126, ← Matrix.map_mul, ← Matrix.map_mul, e]
omit hl in
theorem mem_of_submodule_complex_lem_6 (aux_sym_1305 : ∀ c : ℂ, (∀ σ : aux_sym_5908, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (h : τ ∈ aux_sym_9078.aux_sym_5808 g) {N : Submodule ℂ (AuxNs196 g ℂ)}
    (n1 : 1 ∈ N) (aux_sym_6544 : ∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N) (aux_sym_1186 : ∀ t : aux_sym_5908, ∀ a ∈ N, a.map t ∈ N) (aux_sym_9071 : (aux_sym_822 τ).map ofReal ∈ N)
    {Λ : AuxNs196 g ℂ} {x} (m : x ∈ aux_sym_13 (D.aux_decl_364 (π τ))) (e : ∀ z ∈ aux_sym_13 ⊤, Λ * aux_sym_6249 ρ ℂ z - aux_sym_6249 ρ ℂ z * Λ = aux_sym_6249 ρ ℂ (ad D.L ℂ x *ᵥ z)) : Λ ∈ N := by
  have aux_sym_5862 : ∀ x : aux_sym_3583 D.n ℂ, x ∈ aux_sym_13 ⊤ := fun x => aux_lem_3956.2 fun _ => trivial
  have hom := fun x z => complex_eq_lem_388 (U := ⊤) (fun x _ z _ => s.2.2.2.1 x z) x (aux_sym_5862 x) z (aux_sym_5862 z)
  obtain ⟨r, p⟩ := aux_sym_5205 (c := Λ - aux_sym_6249 ρ ℂ x) fun A p => by
    obtain ⟨z, rfl⟩ := (s.2.1 A).1 p
    rw [RingHom.mapMatrix_apply, show (ρ z).map (Rat.castHom ℂ) = _ from (aux_eq_lem_6151 ρ ℂ z).symm]
    change _ * (_ - _) = (_ - _) * _
    linear_combination (norm := noncomm_ring) -((e _ (aux_sym_5862 fun i => z i)).trans (hom _ _))
  rw [eq_add_of_sub_eq p]
  refine add_mem (N.smul_mem r n1) (aux_lem_4604 (W := N.comap (aux_sym_6249 ρ ℂ)) (fun z p => complex_eq_lem_441 z ▸ (sInf_le ⟨fun a p b q => ?_, aux_sym_3800.1
    (aux_decl_209 aux_sym_1305 (W := N.comap (aux_sym_6249 ρ ℂ)) (fun t w p =>
      Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (eq_of_ring_hom_lem_241 (t : ℂ →+* ℂ) ρ w).symm (aux_sym_1186 t _ p))) (fun q p => complex_eq_lem_441 q ▸ aux_sym_4536 p) ?_)⟩ :
        D.aux_decl_364 (π τ) ≤ aux_decl_11 (Rat.castHom ℂ) (N.comap (aux_sym_6249 ρ ℂ))) p) m)
  · exact mem_of_submodule_ring_hom_lem_2 (aux_lem_20762 _ a b) (Submodule.mem_comap.2 (hom _ _ ▸ aux_sym_6544 _ p _ q))
  · refine (N.smul_mem_iff (two_ne_zero (α := ℂ))).1 (Set.mem_of_eq_of_mem ?_ aux_sym_9071)
    rw [complex_eq_lem_393, s.2.2.2.2.2 τ h]
    exact Matrix.ext fun _ _ => (ofReal_mul 2 _).symm

end aux_sym_6671.aux_sym_3199.aux_sym_9917
