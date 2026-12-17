import Proofs.Valuation.ValuationPolyMatrix6

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_7725
open aux_sym_6671 aux_sym_6671.aux_sym_3199 aux_sym_6671.aux_sym_3199.W Matrix Module aux_sym_6671.L
open aux_sym_6671.Lie (Sub aux_sym_1028)

variable {n c₀ : ℕ} {L : MatrixSumStruct n} {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {O : ValuationSubring K} {β c y : K} {U : aux_sym_10453 n K}
def AuxNs5403 (d : Loc L ι c₀ O β U) : Prop := ∀ c (h : c ≠ 0) (E : Matrix ι ι K), matrixDef_318 O E → E * E = E → ∀ g : ι → d.Γ,
  (∀ γ : d.Γ, ∃ j, (1 - E) * ((g j)⁻¹ * γ).1.2.1 * E ∈ aux_sym_10448 O h ∧ (1 - E) * (γ⁻¹ * g j).1.2.1 * E ∈ aux_sym_10448 O h) →
    ∀ x ∈ U, matrixDef_318 O (d.ρ x) → (1 - E) * β • d.ρ x * E ∈ aux_sym_10448 O h
theorem AuxNs5403.up {d : Loc L ι c₀ O β U} (s : AuxNs5403 d) (m : c ∈ O) : AuxNs5403 (up d m) := fun t h E i e g a x p q => by
  rw [mul_smul, mul_smul_comm, smul_mul_assoc]
  exact Submodule.smul_mem _ (⟨c, m⟩ : O) (s t h E i e g a x p q)
section
variable (O U) (V : aux_sym_10453 n K) (ρ : aux_sym_3583 n K →ₗ[K] Matrix ι ι K)
def aux_sym_11009 (g : aux_sym_5046 n K) (h : Matrix ι ι K) : Prop := matrixDef_318 O g ∧ matrixDef_318 O h ∧ ∀ x ∈ U, g *ᵥ x ∈ U ∧ (x ∈ V → g *ᵥ x ∈ V) ∧
  h * ρ x = ρ (g *ᵥ x) * h
def AuxStruct196 (h h' : Matrix ι ι K) : Prop := h * h' = 1 ∧ ∃ g g', g * g' = 1 ∧ aux_sym_11009 O U V ρ g h ∧ aux_sym_11009 O U V ρ g' h'
def aux_sym_899 (c : K) (A : Matrix ι ι K) : Prop := ∀ i j, O.valuation (A i j) < O.valuation c
def matrixDef_256 (β : K) : Prop := ∀ c ≠ 0, ∀ E : Matrix ι ι K, matrixDef_318 O E → E * E = E → ∀ s s' : ι → Matrix ι ι K,
  (∀ j, AuxStruct196 O U V ρ (s j) (s' j)) → (∀ h h', AuxStruct196 O U V ρ h h' → ∃ j, aux_sym_899 O c ((1 - E) * (s' j * h) * E) ∧
    aux_sym_899 O c ((1 - E) * (h' * s j) * E)) → ∀ x ∈ U, matrixDef_318 O (ρ x) → aux_sym_899 O c ((1 - E) * β • ρ x * E)
variable {O U V ρ}
theorem aux_sym_11009.mul {g g' h h'} (p : aux_sym_11009 O U V ρ g h) (q : aux_sym_11009 O U V ρ g' h') : aux_sym_11009 O U V ρ (g * g') (h * h') :=
  ⟨O.toSubring.matrix.mul_mem p.1 q.1, O.toSubring.matrix.mul_mem p.2.1 q.2.1, fun x m => by
    obtain ⟨a, b, e⟩ := q.2.2 x m
    obtain ⟨a', b', e'⟩ := p.2.2 _ a
    rw [← mulVec_mulVec]
    exact ⟨a', b' ∘ b, by rw [mul_assoc, e, ← mul_assoc, e', mul_assoc]⟩⟩
theorem aux_sym_11009.aux_sym_62 : aux_sym_11009 O U V ρ 1 1 := ⟨one_mem O.toSubring.matrix, one_mem O.toSubring.matrix, fun x m => by simp [m]⟩
end
def aux_sym_4537 (d : Loc L ι c₀ O β U) : Loc L ι c₀ O β U :=
  { d with
    Γ := { carrier := {γ | aux_sym_11009 O U (d.𝔰 ⊔ d.𝔢) d.ρ γ.1.1 γ.2.1 ∧ aux_sym_11009 O U (d.𝔰 ⊔ d.𝔢) d.ρ γ⁻¹.1.1 γ⁻¹.2.1}
           mul_mem' := fun p q => ⟨p.1.mul q.1, q.2.mul p.2⟩
           one_mem' := ⟨aux_sym_11009.aux_sym_62, aux_sym_11009.aux_sym_62⟩
           inv_mem' := fun p => ⟨p.2, p.1⟩ }
    grp := fun _ h => h.1 }
theorem aux_lem_29540 {d : Loc L ι c₀ O β U} (s : d.AuxNs4273) : (aux_sym_4537 d).AuxNs4273 := fun Γ _ a b ⟨π, h_step_47251, e⟩ x p q =>
  have l : d.Γ ≤ (aux_sym_4537 d).Γ := fun γ m => ⟨d.grp γ m, d.grp _ (inv_mem m)⟩
  Submodule.span_mono (Set.image_mono inf_le_left) (s (Γ ⊓ d.Γ) inf_le_right
    ((Subgroup.inf_relIndex_right _ _).trans_ne fun z => a (Subgroup.relIndex_eq_zero_of_le_right l z))
    ((Subgroup.inf_relIndex_right _ _).trans_le ((Subgroup.relIndex_le_of_le_right l a).trans b))
    ⟨π, h_step_47251, fun γ m u => ⟨e γ (l m) u, m⟩⟩ x p q)
theorem aux_iff_lem_1501 (d : Loc L ι c₀ O β U) : AuxNs5403 (aux_sym_4537 d) ↔ matrixDef_256 O U (d.𝔰 ⊔ d.𝔢) d.ρ β := by
  have k : ∀ γ : (aux_sym_4537 d).Γ, AuxStruct196 O U (d.𝔰 ⊔ d.𝔢) d.ρ γ.1.2.1 γ⁻¹.1.2.1 := fun γ => ⟨γ.1.2.mul_inv, _, _, γ.1.1.mul_inv, γ.2⟩
  have k' : ∀ h h', AuxStruct196 O U (d.𝔰 ⊔ d.𝔢) d.ρ h h' → ∃ γ : (aux_sym_4537 d).Γ, γ.1.2.1 = h ∧ γ⁻¹.1.2.1 = h' := fun h h' ⟨e, g, g', e', p⟩ =>
    ⟨⟨(⟨g, g', e', mul_eq_one_comm.1 e'⟩, ⟨h, h', e, mul_eq_one_comm.1 e⟩), p⟩, rfl, rfl⟩
  refine ⟨fun s c h E i e u u' p a => ?_, fun s c h E i e g a => s c h E i e _ _ (fun j => k (g j)) fun u u' p => ?_⟩
  · choose g g1 g2 using fun j => k' _ _ (p j)
    obtain rfl := funext g1
    obtain rfl := funext g2
    exact s c h E i e g fun γ => a _ _ (k γ)
  · obtain ⟨γ, rfl, rfl⟩ := k' _ _ p
    exact a γ
def aux_sym_6806 (A : aux_sym_5046 n K) : aux_sym_10453 n K := LinearMap.ker A.mulVecLin
theorem aux_surjective_lem_6 : Function.Surjective (aux_sym_6806 : aux_sym_5046 n K → _) := fun V => by
  obtain ⟨f, h⟩ := LinearMap.exists_extend (LinearMap.id (R := K) (M := V))
  refine ⟨LinearMap.toMatrix' (LinearMap.id - V.subtype ∘ₗ f), Submodule.ext fun x => ?_⟩
  rw [aux_sym_6806, LinearMap.mem_ker, mulVecLin_apply, LinearMap.toMatrix'_mulVec]
  exact sub_eq_zero.trans ⟨fun e => Set.mem_of_eq_of_mem e (f x).2, fun m => (congrArg Subtype.val (LinearMap.congr_fun h ⟨x, m⟩)).symm⟩
variable (L c₀ O β y U) in
def aux_sym_995 (Z 𝔢 𝔰 𝔱 : aux_sym_10453 n K) (e : Fin n → aux_sym_5046 n K) (ρ : aux_sym_3583 n K →ₗ[K] Matrix ι ι K) (f : Fin n → aux_sym_3583 n K) : Prop :=
  (aux_sym_10233 L 𝔢 ∧ aux_sym_10233 L U ∧ aux_sym_10233 L 𝔰 ∧ ∀ x ∈ 𝔰, x ∈ 𝔢 ⊔ U) ∧ ((∀ a ∈ Z, AuxNs4985 L a (Z ⊔ 𝔢 ⊔ U)) ∧ ∀ a ∈ 𝔢, AuxNs4985 L a U) ∧
  ((∀ i, f i ∈ Z ∧ ∀ χ, ∃ m : Finset.Icc (-c₀ : ℤ) c₀, ad L K (f i) * e χ = (m.1 : K) • e χ) ∧
    ∀ x ∈ Z, ∃ a : Fin n → K, ∑ i, a i • f i = x) ∧ (∀ a, AuxNs4985 L a (Z ⊔ 𝔢 ⊔ 𝔰) → AuxNs4985 L a U) ∧
  (((∀ χ, e χ * e χ = e χ) ∧ (∀ χ ψ, χ ≠ ψ → e χ * e ψ = 0) ∧ ∑ χ, e χ = 1) ∧ (∀ χ, matrixDef_318 O (β • e χ)) ∧ (∀ x ∈ 𝔱, x ∈ 𝔰) ∧
    (∀ x ∈ 𝔰, AuxNs4985 L x 𝔱 → x ∈ 𝔱) ∧ ∀ s ∈ 𝔱 ⊔ Z, ∃ a : Fin n → K, ∑ i, a i • e i = ad L K s) ∧ (β ∈ O ∧ AuxNs882 L O β 𝔢) ∧
  ((∀ x ∈ U, ∀ z ∈ U, ρ x = ρ z → x = z) ∧ ∀ x ∈ U, (∀ x' ∈ U, ρ (aux_sym_1028 L K x x') = ρ x * ρ x' - ρ x' * ρ x) ∧
    (AuxStruct101 O x → matrixDef_318 O (β • ρ x)) ∧ ((∀ a ∈ U, matrixDef_318 O (ρ a) → (ρ x * ρ a).trace ∈ O) → matrixDef_318 O (β • ρ x))) ∧
  matrixDef_256 O U (𝔰 ⊔ 𝔢) ρ β ∧ ∃ x ∈ U, (∀ a ∈ U, AuxStruct101 O a → x ⬝ᵥ aux_sym_9261 L K *ᵥ a ∈ O) ∧ ∃ i, y = x i
variable (L ι c₀ O) in
def AuxNs5395 (p : K × K) : Prop := ∃ (u z e s t : aux_sym_5046 n K) (ε : Fin n → aux_sym_5046 n K) (r : Fin n → Matrix ι ι K) (f : Fin n → aux_sym_3583 n K),
  aux_sym_995 c₀ L O p.1 p.2 (aux_sym_6806 u) (aux_sym_6806 z) (aux_sym_6806 e) (aux_sym_6806 s) (aux_sym_6806 t) ε (Fintype.linearCombination K r) f
variable (L ι c₀ O) in
def AuxNs3026 (p : K × K) : Prop := ∃ (U : aux_sym_10453 n K) (d : Loc L ι c₀ O p.1 U), AuxNs5403 (aux_sym_4537 d) ∧
  ∃ x ∈ U, (∀ a ∈ U, AuxStruct101 O a → x ⬝ᵥ aux_sym_9261 L K *ᵥ a ∈ O) ∧ ∃ i, p.2 = x i
open Polynomial in
theorem aux_sym_7835 {A E : aux_sym_5046 n K} {t : K} (h : A * E = t • E) (p : ℤ[X]) : aeval A p * E = aeval t p • E := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, ← Algebra.smul_def, algebraMap_smul]
  | add p q a b => rw [map_add, map_add, add_mul, add_smul, a, b]
  | monomial k a b => rw [pow_succ, ← mul_assoc, map_mul _ _ X, map_mul _ _ X, aeval_X, aeval_X, mul_assoc, h, mul_smul_comm, b,
      smul_smul, mul_comm]
theorem aux_iff_lem_767 [CharZero K] {p : K × K} : AuxNs5395 c₀ L ι O p ↔ AuxNs3026 c₀ L ι O p := by
  have pr : ∀ t : K, Polynomial.aeval t (∏ i ∈ Finset.Icc (-c₀ : ℤ) c₀, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0 ↔
      ∃ m : Finset.Icc (-c₀ : ℤ) c₀, t = m.1 := fun t => by simp [Finset.prod_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro ⟨u, z, e, s, t, ε, r, f, a1, a2, ⟨a3, h_step_34020⟩, aux_sym_6438, ⟨aux_sym_6135, aux_sym_1912, a7, aux_sym_10581, aux_sym_6807⟩, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩
    refine ⟨_, ⟨aux_sym_6806 z, aux_sym_6806 e, aux_sym_6806 s, ε, _, ⊥, ⟨⟨aux_lem_22225 a1.1, aux_lem_22225 a1.2.1, aux_lem_22225 a1.2.2.1, a1.2.2.2⟩, a2, fun x m => ?_, aux_sym_6438⟩,
      ⟨⟨⟨aux_sym_6135.1, aux_sym_6135.2.1⟩, aux_sym_6135.2.2⟩, aux_sym_1912, _, a7, aux_sym_10581, fun x m => (Submodule.mem_span_range_iff_exists_fun K).2 (aux_sym_6807 x m)⟩, aux_sym_8407, aux_sym_6691,
      fun γ m => Subgroup.mem_bot.1 m ▸ aux_sym_11009.aux_sym_62⟩, (aux_iff_lem_1501 _).2 aux_sym_5404, aux_sym_9087⟩
    obtain ⟨a, rfl⟩ := h_step_34020 x m
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a3 i).1, (mul_one _).symm.trans ?_⟩)
    rw [← aux_sym_6135.2.2, Finset.mul_sum]
    exact Finset.sum_eq_zero fun χ _ => ((a3 i).2 χ).elim fun m h => by rw [aux_sym_7835 h, (pr _).2 ⟨m, rfl⟩, zero_smul]
  · rintro ⟨U, d, aux_sym_5404, aux_sym_9087⟩
    rw [aux_iff_lem_1501] at aux_sym_5404
    obtain ⟨Z, E, S, ε, ρ, Γ, ⟨a1, a2, a3, aux_sym_6438⟩, ⟨aux_sym_6135, aux_sym_1912, T, a7, aux_sym_10581, aux_sym_6807⟩, aux_sym_8407, aux_sym_6691, aux_sym_3389⟩ := d
    obtain ⟨f, f1, f2⟩ := aux_lem_13066 (S := {z ∈ Z | aux_sym_9732 c₀ (ad L K z)}) ⟨zero_mem _, by
      rw [aux_sym_9732, ← Finset.mul_prod_erase _ _ (a := 0) (by simp), map_mul]; simp [aux_eq_zero_lem_1359]⟩
    obtain ⟨r, rfl⟩ : ∃ r, Fintype.linearCombination K r = ρ := ⟨fun i => ρ (Pi.single i 1), LinearMap.ext fun x => by
      simp only [Fintype.linearCombination_apply, ← map_smul, ← map_sum, ← pi_eq_sum_univ']⟩
    obtain ⟨u, rfl⟩ := aux_surjective_lem_6 U
    obtain ⟨z, rfl⟩ := aux_surjective_lem_6 Z
    obtain ⟨e, rfl⟩ := aux_surjective_lem_6 E
    obtain ⟨s, rfl⟩ := aux_surjective_lem_6 S
    obtain ⟨t, rfl⟩ := aux_surjective_lem_6 T
    have h_step_34947 := fun x m => (Submodule.mem_span_range_iff_exists_fun K).1 (aux_sym_6807 x m)
    refine ⟨u, z, e, s, t, ε, r, f, ⟨aux_lem_19419 a1.1, aux_lem_19419 a1.2.1, aux_lem_19419 a1.2.2.1, a1.2.2.2⟩, a2, ⟨fun i => ⟨(f1 i).1, fun χ => ?_⟩,
      fun x m => f2 x (a3 m)⟩, aux_sym_6438, ⟨⟨aux_sym_6135.idem, aux_sym_6135.ortho, aux_sym_6135.complete⟩, aux_sym_1912, a7, aux_sym_10581, h_step_34947⟩, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩
    obtain ⟨a, h⟩ := h_step_34947 _ (Submodule.mem_sup_right (f1 i).1)
    have k : ad L K (f i) * ε χ = a χ • ε χ := by
      rw [← h, Finset.sum_mul, Finset.sum_eq_single χ (fun ψ _ o => by rw [smul_mul_assoc, aux_sym_6135.ortho o, smul_zero]) (by simp),
        smul_mul_assoc, (aux_sym_6135.idem χ).eq]
    obtain o | o := smul_eq_zero.1 ((aux_sym_7835 k _).symm.trans ((congrArg (· * ε χ) (f1 i).2).trans (zero_mul _)))
    · obtain ⟨m, o⟩ := (pr _).1 o
      exact ⟨m, by rw [k, o]⟩
    · exact ⟨⟨0, by simp⟩, by rw [o, mul_zero, smul_zero]⟩
theorem AuxNs3026.aux_sym_303 {u u' : K} (a : u ∈ O) (b : u' ∈ O) : AuxNs3026 c₀ L ι O (β, y) → AuxNs3026 c₀ L ι O (u * β, u' * y) :=
  fun ⟨U, d, s, x, m, h, i, e⟩ => ⟨U, up d a, s.up a, u' • x, U.smul_mem _ m, fun z p q => smul_dotProduct u' x _ ▸ mul_mem b (h z p q),
    i, congrArg (u' * ·) e⟩

end aux_sym_4729.aux_sym_7725
