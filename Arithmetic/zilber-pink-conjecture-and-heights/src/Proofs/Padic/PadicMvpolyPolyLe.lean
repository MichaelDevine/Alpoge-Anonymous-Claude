import Proofs.Padic.PadicMvpolyPoly3
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4
import Proofs.Matrix.MatrixLinearMapRingHomIff3

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_6671.aux_sym_10769.K
open Matrix Polynomial aux_sym_6671.L
open Lie (aux_sym_1028 AuxNs120)
open NormedSpace (exp)
open AuxNs2111 (aux_sym_7951 aux_sym_7954)
open AuxNs5964 (aux_sym_34)
variable {n m : ℕ} {D D₁ : AuxStruct54} {y : aux_sym_3583 D.n ℝ}

theorem aux_sym_10867 (h : y ∈ D.X) : ∃ U, D.AuxNs458 U y ∧ U ≤ D.aux_decl_364 y ∧ D.aux_sym_1508 (D.aux_decl_364 y) ≤ U := by
  obtain ⟨U, s, a, b⟩ : ∃ U, D.Sub U ∧ aux_sym_4713 (D.aux_decl_364 y) ⊓ D.pp y ≤ aux_sym_4713 U ∧ ∀ V, D.Sub V → aux_sym_4713 (D.aux_decl_364 y) ⊓ D.pp y ≤ aux_sym_4713 V → U ≤ V :=
    ⟨sInf {V | D.Sub V ∧ aux_sym_4713 (D.aux_decl_364 y) ⊓ D.pp y ≤ aux_sym_4713 V}, aux_lem_26039 fun _ => And.left, fun _ c => aux_iff_lem_1676.2 fun _ d => d.2 c,
      fun V c d => sInf_le ⟨c, d⟩⟩
  have le := b _ (aux_lem_32166 h).2.1 inf_le_left
  have c : ∀ x ∈ D.aux_decl_364 y, ad D.L ℝ y *ᵥ aux_sym_8218 x ∈ aux_sym_4713 U := fun x k => a ⟨(aux_lem_4423 (aux_lem_32166 h)).2.2 x k, _, rfl⟩
  have e : ∀ w, w ∈ aux_sym_2902.aux_sym_6519 D (D.aux_decl_364 y) U ↔ ∀ x ∈ D.aux_decl_364 y, ad D.L ℚ w *ᵥ x ∈ U := fun w => by simp [aux_sym_2902.aux_sym_6519, aux_eq_lem_10312 w]
  refine ⟨U, ⟨⟨h, s, fun x k => c x (le k)⟩, fun V d f => b V d ((le_inf a inf_le_right).trans f)⟩, le, Submodule.span_le.2 ?_⟩
  rintro _ ⟨x, k, x', k', rfl⟩
  refine (e x).1 ((show D.aux_decl_364 y ≤ aux_sym_2902.aux_sym_6519 D (D.aux_decl_364 y) U from sInf_le ⟨fun w p w' p' => (e _).2 fun z q => ?_, aux_lem_33201.2 fun φ => (e _).2 fun z q =>
    aux_eq_lem_3564 φ y z ▸ aux_lem_33201.1 (c z q) φ⟩) k) x' k'
  rw [aux_eq_lem_5927, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_mem ((e w).1 p _ (le ((e w').1 p' z q))) ((e w').1 p' _ (le ((e w).1 p z q)))
theorem aux_sym_3262 {l : ℕ} [Fact l.Prime] (j : ℚ_[l] →+* ℂ) {u : ℕ → aux_sym_5046 n ℤ} {v : ℕ → aux_sym_5046 m ℤ} {a : aux_sym_5046 n ℤ_[l]} {b : aux_sym_5046 m ℤ_[l]} {α β}
    (h : aux_sym_5838 u v α β) (p : ∀ j i i', (l : ℤ_[l]) ^ j ∣ a i i' - u (l ^ j) i i') (q : ∀ j i i', (l : ℤ_[l]) ^ j ∣ b i i' - v (l ^ j) i i') :
    auxDef_268 j b * aux_decl_38 α = aux_decl_38 β * auxDef_268 j a := by
  obtain ⟨d, A, B, d0, e, f, c⟩ := h
  have k : b * A.map Int.cast = B.map Int.cast * a := Matrix.ext fun i i' => sub_eq_zero.1 (by_contra fun z => by
    obtain ⟨s, t⟩ := FiniteMultiplicity.of_not_isUnit PadicInt.p_nonunit z
    have := dvd_sub (dvd_add (Int.cast_dvd_cast (α := ℤ_[l]) _ _ (c _ (pow_pos (NeZero.pos l) (s + 1)) i i')) (by
      exact_mod_cast Finset.dvd_sum (s := .univ) fun r _ => (q (s + 1) i r).mul_right (A r i')))
      (by exact_mod_cast Finset.dvd_sum (s := .univ) fun r _ => (p (s + 1) r i').mul_left (B i r))
    exact t (show _ ∣ ∑ r, b i r * A r i' - ∑ r, B i r * a r i' by simpa [Matrix.mul_apply, mul_sub, sub_mul] using this))
  have g : ∀ {A : Matrix (Fin m) (Fin n) ℤ} {α}, A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α →
      (A.map Int.cast).map (j.comp PadicInt.Coe.ringHom) = (d : ℂ) • aux_decl_38 α := fun e => Matrix.ext fun i i' => by
    simpa using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i i')
  replace k := Matrix.map_mul.symm.trans ((congrArg (Matrix.map · (j.comp PadicInt.Coe.ringHom)) k).trans Matrix.map_mul)
  rw [g e, g f, Matrix.mul_smul, Matrix.smul_mul] at k
  exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') k
theorem complex_eq_lem_44 (Q : aux_sym_7951 m ℂ) (X : Matrix (Fin m) (Fin n) ℂ) (Y : Matrix (Fin n) (Fin m) ℂ) : 
    ∃ Q', ∀ g : aux_sym_5046 n ℂ, aux_sym_4538 Q' g = aux_sym_4538 Q (X * g * Y) :=
  ⟨Q.aeval fun i => ∑ b, (∑ a, .C (X i.1 a) * .X (a, b)) * .C (Y b i.2), fun g => (MvPolynomial.comp_aeval_apply _
    (MvPolynomial.aeval _) Q).trans (congrArg (Q.eval ·) (funext fun i => by simp [Matrix.mul_apply]))⟩
theorem aux_sym_7063 {α : Matrix (Fin m) (Fin n) ℚ} (h : Function.Injective α.mulVec) : ∃ β : Matrix (Fin n) (Fin m) ℚ, β * α = 1 :=
  let ⟨f, e⟩ := (toLin' α).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
  ⟨LinearMap.toMatrix' f, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', e, toLin'_one])⟩
theorem aux_eq_lem_12289 {k : ℕ} (α : Matrix (Fin m) (Fin n) ℚ) (β : Matrix (Fin n) (Fin k) ℚ) : aux_decl_38 (α * β) = aux_decl_38 α * aux_decl_38 β :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem aux_eq_lem_8533 : aux_decl_38 (1 : aux_sym_5046 n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem eq_of_matrix_lem_560 (α : Matrix (Fin m) (Fin n) ℚ) (y : aux_sym_3583 n ℝ) : aux_decl_38 α *ᵥ aux_sym_255 y = aux_sym_255 (aux_sym_4062 α *ᵥ y) :=
  (mulVec_smul _ _ _).trans (congrArg _ (funext fun i => by simp [mulVec, dotProduct, aux_sym_135, aux_sym_4062]))
theorem aux_decl_49 {φ : Matrix (Fin D.n) (Fin D₁.n) ℂ} (h : ∀ x, φ * ad D₁.L ℂ x = ad D.L ℂ (φ *ᵥ x) * φ) {c : aux_sym_3583 D.n ℂ}
    (z : ad D.L ℂ c * φ = 0) {x x' : aux_sym_3583 D₁.n ℂ} (a : aux_sym_8878 D.L (φ *ᵥ x + c)) (k : aux_sym_8668 (aux_sym_1028 D₁.L ℂ) x x') : ∃ l : List (aux_sym_3583 D.n ℂ),
      (∀ Z ∈ l, (∃ w, Z = φ *ᵥ w) ∧ ad D.L ℂ Z ^ 3 = 0) ∧ AuxNs120 D.L (l.map D.e2).prod ∧ (l.map D.e2).prod *ᵥ (φ *ᵥ x + c) = φ *ᵥ x' + c := by
  have s : ∀ a b, φ *ᵥ a + c - (φ *ᵥ b + c) = φ *ᵥ (a - b) := fun a b => by rw [add_sub_add_right_eq_sub, mulVec_sub]
  have b : ∀ a b, aux_sym_1028 D.L ℂ (φ *ᵥ a + c) (φ *ᵥ b + c) = φ *ᵥ aux_sym_1028 D₁.L ℂ a b := fun a b => by
    rw [aux_sym_1028, aux_sym_1028, aux_sym_5935, add_mulVec, mulVec_add, mulVec_add, aux_eq_lem_10312 _ c, aux_sym_6513]
    simp only [mulVec_mulVec, z, h, zero_mulVec, neg_zero, add_zero]
  induction k with
  | refl => exact ⟨[], by simp, ⟨isUnit_one, fun x => by simp⟩, one_mulVec _⟩
  | @tail _ q k e i =>
    obtain ⟨l, l1, aux_sym_1247, aux_sym_2187⟩ := i
    obtain ⟨Z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_sym_192 (y := φ *ᵥ q + c) (aux_sym_4780 (aux_lem_29561 (φ *ᵥ · + c) _ s b k) a).1
      (by rw [b, s, s]; exact e.imp (congrArg _) (congrArg _))
    exact ⟨Z :: l, List.forall_mem_cons.2 ⟨⟨aux_sym_7014.elim (fun e => ⟨_, e.trans (s _ _)⟩) fun e => ⟨_, e.trans (s _ _)⟩, aux_sym_619⟩, l1⟩,
      ⟨(IsUnit.of_mul_eq_one _ (eq_of_complex_lem_670 aux_sym_619)).mul aux_sym_1247.1, (complex_lem_91 aux_sym_619).mul aux_sym_1247.2⟩, (mulVec_mulVec _ _ _).symm.trans (aux_sym_2187 ▸ aux_sym_2634.symm)⟩

theorem aux_sym_3332 : auxDef_7204 := fun _ _ aux_sym_4751 aux_sym_7269 _ aux_sym_10861 aux_sym_3463 hul S ht D y k hk l _ j => by
  obtain ⟨_, t, u1, aux_sym_8753⟩ := aux_sym_10867 hk.1
  obtain ⟨D₁, φ, aux_sym_1168, i, rfl⟩ := aux_sym_10861.1 D _ y t
  obtain ⟨D', α, U₀, ho, i', ⟨s1, E, p, s2, aux_sym_7098⟩, m, aux_sym_2932⟩ := hul D₁ aux_sym_1168.1
  obtain ⟨r₀, _, r2, aux_sym_10448⟩ := aux_sym_7269 D' U₀ ⟨s1, E, p, s2, aux_sym_7098⟩
  have aux_sym_3129 := ho.2 _ aux_sym_1168.1.1.1
  obtain ⟨a1, a2⟩ := aux_sym_10861.2 D₁ D (S.C _) (S.C _) φ _ y aux_sym_1168
  obtain ⟨a3, aux_sym_6438⟩ := aux_sym_10861.2 D₁ D' (S.C _) (S.C _) α D₁.y₀ _ ⟨aux_sym_1168.1, aux_sym_3129, fun x _ => ⟨fun x' _ => by
    rw [mulVec_mulVec, ho.1, mulVec_mulVec], by rw [← eq_of_matrix_lem_481, mulVec_mulVec, mulVec_mulVec, aux_eq_lem_6556 ho]; rfl⟩⟩
  obtain ⟨k₁, l1, h1⟩ := (a2 k).1 i hk
  obtain ⟨k₂, aux_sym_1247, h2⟩ := (aux_sym_6438 k₁).2 ho rfl h1
  obtain ⟨h', c', hu⟩ := ht D' ⟨E, p, s2⟩ r₀ r2 _ k₂ (aux_sym_10448 _ aux_sym_3129 (comap_iff_of_matrix_lem.1 (aux_lem_33201.2 fun _ => m _))) h2 l j
  obtain ⟨ρ, aux_sym_8407, -⟩ := aux_sym_3463 D _ k y l hk
  obtain ⟨ρ₁, aux_sym_6691, -⟩ := aux_sym_3463 D₁ _ k₁ _ l h1
  obtain ⟨ψ, e1⟩ := aux_sym_7063 i
  obtain ⟨β, e2⟩ := aux_sym_7063 i'
  replace e2 := (aux_eq_lem_12289 _ _).symm.trans ((congrArg aux_decl_38 e2).trans aux_eq_lem_8533)
  have hα : ∀ x, aux_decl_38 α * ad D₁.L ℂ x = ad D'.L ℂ (aux_decl_38 α *ᵥ x) * aux_decl_38 α := aux_lem_29620 (Rat.castHom ℂ) ho.1
  have hφ : ∀ x, aux_decl_38 φ * ad D₁.L ℂ x = ad D.L ℂ (aux_decl_38 φ *ᵥ x) * aux_decl_38 φ := aux_lem_29620 (Rat.castHom ℂ) fun x => ext_iff_mulVec.2 fun x' => by
    rw [← mulVec_mulVec, (aux_sym_1168.2.2 x trivial).1 x' trivial, mulVec_mulVec]
  have g : ∀ σ a, aux_sym_34 k₂ σ → aux_sym_7954 (S.C D') σ _ _ a → auxDef_268 j a * aux_decl_38 α = aux_decl_38 α * auxDef_268 j (ρ₁ σ) ∧ auxDef_268 j (ρ σ) * aux_decl_38 φ = aux_decl_38 φ * auxDef_268 j (ρ₁ σ) :=
    fun σ a f ⟨w, p, q⟩ =>
      let ⟨_, p1, aux_sym_1323⟩ := ((aux_sym_6691 σ fun z h => f z (aux_sym_1247 h)).1 _).2 rfl
      let ⟨_, p2, aux_sym_1492⟩ := ((aux_sym_8407 σ fun z h => f z (aux_sym_1247 (l1 h))).1 _).2 rfl
      ⟨aux_sym_3262 j (a3 _ _ _ p1 p) aux_sym_1323 q, aux_sym_3262 j (a1 _ _ _ p1 p2) aux_sym_1323 aux_sym_1492⟩
  have lin : ∀ X Y Z : aux_sym_5046 D'.n ℂ, (∀ σ a, aux_sym_34 k₂ σ → aux_sym_7954 (S.C D') σ _ _ a → X * auxDef_268 j a * Y = Z) → X * ad D'.L ℂ h' * Y = 0 :=
    fun X Y Z h => by
      have k : ∀ z, z ≠ 0 → X * aux_decl_54 (ad D'.L ℂ h') z * Y = Z := fun z z0 => Matrix.ext fun a b => by
        obtain ⟨Q, e⟩ := complex_eq_lem_44 (.X (a, b) - .C (Z a b)) X Y
        simpa [aux_sym_4538, sub_eq_zero] using (e _).symm.trans (hu Q (fun σ a f m => by rw [e, h σ a f m]; simp [aux_sym_4538]) z z0)
      have := sub_eq_zero.2 ((k 2 two_ne_zero).trans (k 2⁻¹ (inv_ne_zero two_ne_zero)).symm)
      rwa [← sub_mul, ← mul_sub, show aux_decl_54 _ 2 - aux_decl_54 _ 2⁻¹ = (3 / 2 : ℂ) • ad D'.L ℂ h' by simp only [aux_decl_54, inv_inv]; module,
        mul_smul_comm, smul_mul_assoc, smul_eq_zero_iff_right (by norm_num)] at this
  have n1 : ad D'.L ℂ h' * aux_decl_38 α = aux_decl_38 α * (aux_decl_38 β * ad D'.L ℂ h' * aux_decl_38 α) := by
    have := congrArg (· * aux_decl_38 α) (lin (1 - aux_decl_38 α * aux_decl_38 β) (aux_decl_38 α * aux_decl_38 β) 0 fun σ a f m => by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (aux_decl_38 α), (g σ a f m).1, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc _ (aux_decl_38 β), e2]
      simp)
    simpa only [Matrix.mul_assoc, e2, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.zero_mul, sub_eq_zero] using this
  obtain ⟨h, aux_sym_8600⟩ := eq_of_matrix_lem_467 D₁.mem (δ := aux_decl_38 β * ad D'.L ℂ h' * aux_decl_38 α) fun x => by
    generalize aux_decl_38 β * ad D'.L ℂ h' * aux_decl_38 α = δ at n1
    have : aux_decl_38 α * ad D₁.L ℂ (δ *ᵥ x) = aux_decl_38 α * (δ * ad D₁.L ℂ x - ad D₁.L ℂ x * δ) := by
      rw [hα, mulVec_mulVec, ← n1, ← mulVec_mulVec, aux_eq_lem_5927, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, n1, ← hα,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, n1, ← hα, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
    simpa only [← Matrix.mul_assoc, e2, one_mul] using congrArg (aux_decl_38 β * ·) this
  rw [aux_sym_8600] at n1
  have c := aux_sym_2932 _ h h' (eq_of_matrix_lem_560 α _ ▸ aux_lem_3554 (connectedComponentIn_subset _ _ aux_sym_3129)) (eq_of_matrix_lem_560 α _ ▸ c') n1 fun b z => by
    refine (Submodule.span_le (p := LinearMap.ker (ad D'.L ℂ h').mulVecLin)).2 ?_ ((aux_sym_4674
      (U := D'.aux_sym_5619 (LinearMap.range α.mulVecLin))).2 fun f => aux_iff_lem_1823.2 ?_)
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨d, B, -, d0, e, -⟩ := aux_sym_2902.aux_lt_lem_566 x x
      have e' : (vecMulVec B 1).map (Int.cast : ℤ → ℚ) = (d : ℚ) • vecMulVec x (1 : aux_sym_3583 D'.n ℚ) := Matrix.ext fun s t => by
        simpa [vecMulVec, aux_sym_7755] using congrFun e s
      have hB := aux_iff_lem_1689.1 (aux_sym_7515 (e ▸ Submodule.smul_mem _ _ a : aux_sym_7755 B ∈ _)) (aux_sym_4062 α *ᵥ D₁.y₀)
        (comap_iff_of_matrix_lem.1 (aux_lem_33201.2 fun _ => LinearMap.mem_range_self _ _))
      have := lin 1 (aux_decl_38 (vecMulVec x 1)) _ fun σ a f ⟨w, p, q⟩ => (congrArg (· * _) (one_mul _)).trans (aux_sym_3262 j (u := 1) (a := 1)
        ⟨d, _, _, d0, e', e', fun N aux_sym_3759 s t => by
          rw [Pi.one_apply, mul_one]
          simpa [Matrix.mul_apply, vecMulVec, mulVec, dotProduct] using aux_sym_4751 D' _ σ _ w p B hB N s aux_sym_3759⟩
        (fun _ s t => by simp [one_apply]) q)
      rw [one_mul] at this
      exact funext fun s => by simpa [Matrix.mul_apply, vecMulVec, mulVec, dotProduct] using congrFun₂ this s s
    rintro _ ⟨x, rfl⟩
    have := congrArg (· *ᵥ fun i => (x i : ℂ)) z
    simp only [← mulVec_mulVec, aux_eq_lem_10312 b, zero_mulVec, neg_eq_zero] at this
    rw [show ad D'.L ℂ _ = aux_decl_38 (ad D'.L ℚ (α *ᵥ x)) from Matrix.ext fun s t => by simp [ad, Matrix.sum_apply, mulVec, dotProduct]] at this
    exact funext fun s => by simpa [mulVec, dotProduct, ← Rat.smul_def] using congrArg f (congrFun this s)
  have z : ad D.L ℂ (aux_sym_255 y - aux_decl_38 φ *ᵥ aux_sym_255 D₁.y₀) * aux_decl_38 φ = 0 := by
    rw [aux_sym_6328, Matrix.sub_mul, ← hφ, aux_sym_255, aux_sym_255, aux_sym_8511, aux_sym_8511, Matrix.smul_mul, Matrix.mul_smul,
      complex_eq_lem_106, complex_eq_lem_106, sub_eq_zero]
    refine congrArg _ (Matrix.ext fun s t => ?_)
    simpa [Matrix.mul_apply, mulVec, dotProduct, aux_sym_8218, aux_sym_4062, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)] using
      congrArg Complex.ofReal (congrFun (aux_sym_1168.2.2 (Pi.single t 1) trivial).2 s)
  obtain ⟨w, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_decl_49 (φ := aux_decl_38 φ) hφ z (by rw [add_sub_cancel]; exact aux_lem_3554 (connectedComponentIn_subset _ _ hk.1)) c
  rw [add_sub_cancel] at aux_sym_9490
  refine ⟨_, w.get, _, fun s => (aux_sym_3055 _ (w.get_mem s)).imp_left ?_, rfl, fun A Q a q x x0 => ?_⟩
  · rintro ⟨v, e⟩
    rw [e, mulVec_eq_sum]
    exact sum_mem fun t _ => (op_smul_eq_smul (v t) ((aux_decl_38 φ)ᵀ t)).symm ▸ Submodule.smul_mem _ (v t) (Submodule.subset_span
      ⟨_, aux_sym_7515 (u1 ⟨Pi.single t 1, rfl⟩), funext fun r => by simp [aux_sym_135, aux_sym_8218]⟩)
  obtain ⟨B, rfl⟩ : ∃ B, A = φ * B := ⟨ψ * A, ext_iff_mulVec.2 fun v => by
    obtain ⟨v', e⟩ := aux_sym_8753 (a v)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← e, mulVecLin_apply, mulVec_mulVec v' ψ, e1, one_mulVec]⟩
  obtain ⟨Q', e⟩ := complex_eq_lem_44 Q (aux_decl_38 φ * aux_decl_38 β) (aux_decl_38 α * aux_decl_38 B)
  have k : ∀ {X : aux_sym_5046 D'.n ℂ} {Y : aux_sym_5046 D₁.n ℂ}, X * aux_decl_38 α = aux_decl_38 α * Y → aux_decl_38 φ * aux_decl_38 β * X * (aux_decl_38 α * aux_decl_38 B) = aux_decl_38 φ * Y * aux_decl_38 B := fun h => by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (aux_decl_38 α), h, ← Matrix.mul_assoc, Matrix.mul_assoc _ (aux_decl_38 β), e2, Matrix.mul_one]
  rw [List.ofFn_comp' w.get, List.ofFn_get, show 1 + _ + _ = aux_decl_54 (ad D.L ℂ (aux_sym_255 y)) x by
    simp only [aux_decl_54, AuxStruct54.aux_sym_68, AuxStruct54.pm, AuxStruct54.aux_sym_905, aux_sym_255, aux_sym_8511, _root_.smul_pow, neg_sq, Complex.I_sq]; module, ← eq_of_matrix_complex_lem_150 (aux_sym_2416.2 _).symm,
    mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 aux_sym_2416.1), aux_sym_9490, aux_eq_lem_12289, ← Matrix.mul_assoc,
    eq_of_matrix_complex_lem_150 (B := ad D₁.L ℂ h) (by rw [aux_sym_5935, Matrix.add_mul, z, add_zero]; exact (hφ h).symm), ← k (eq_of_matrix_complex_lem_150 n1 x), ← e]
  refine hu Q' (fun σ b f m => ?_) x x0
  rw [e, k (g σ b f m).1, ← (g σ b f m).2, Matrix.mul_assoc, ← aux_eq_lem_12289]
  exact q σ _ (fun z h => f z (aux_sym_1247 (l1 h))) (((aux_sym_8407 σ fun z h => f z (aux_sym_1247 (l1 h))).1 _).2 rfl)

end aux_sym_6671.aux_sym_10769.K
