import Proofs.General.AuxDefs4
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly2
set_option autoImplicit false

noncomputable section

open MvPolynomial aux_sym_4033 Matrix

namespace aux_sym_7646
namespace IntermediateFieldDerivationNs22
open aux_sym_4033.AuxNs479

def derivationMatrixCoeffDef (k L : Type) [Field k] [Field L] [Algebra k L] : Prop := ∀ (s N n d a b p : ℕ) (J : Type) [Finite J]
  (τ : Fin p → L) (F : aux_sym_6570 s N L) (h : J → GL (Fin N) L), 0 < a → 0 < b → 0 < p → AlgebraicIndependent k τ →
  AuxNs2921 n d a b F → (∀ (D : Derivation k L L) Y, derivationCoeffSumDef D F = mvpolyMatrixSumDef_6 Y F → ∀ a, D (τ a) = 0) →
  (∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → derivationCoeffSumDef D F = 0 ∧ ∀ j i i', D ((h j).val i i') = 0) →
  ∃ (m : ℕ) (π : (Fin m → Fin p) → L), π ≠ 0 ∧ ∀ O : ValuationSubring L, Over k O →
    (∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧
      (∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
        ∀ i (I : Fin m → Fin p), aux_sym_62 τ i * aux_decl_828 π (fun t => M' (I t)) ∈ O) ∧
    ∀ j, AuxNs6688 (N - (n + 1)) d O (aux_sym_6299 (h j).val F) → ∃ (α : Fin p → aux_sym_384 s N →₀ ℕ) (M M' : Matrix (Fin p) (Fin p) L),
      M' * Mᵀ = 1 ∧ (∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D ((aux_sym_6299 (h j).val F).coeff (α b))) ∧
        ∀ i (I : Fin m → Fin p), aux_sym_62 τ i * aux_decl_828 π (fun t => M' (I t)) ∈ O

theorem aux_lem_8806 (ci : derivationMatrixCoeffDef_2) (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (inst : Algebra ℚ L) :
    @derivationMatrixCoeffDef ℚ L _ _ inst := by
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  intro s N n d a b p J _
  exact ci s N n d a b p L J

theorem of_derivation_matrix_lem_7 {k K L : Type} [Field k] [Field K] [Field L] [Algebra k L] [Algebra K L] {p m : ℕ}
    {O : ValuationSubring L} {Z : Set K} {τ : Fin p → K} {π : (Fin m → Fin p) → L} {ι : Type} [Fintype ι] (z : ι → K)
    (c : Fin p → ι → L) (M M' : Matrix (Fin p) (Fin p) L) (h1 : ∀ i, z i ≠ 0 ∧ z i ∈ Z) (h2 : ∀ b i, c b i ∈ O)
    (h3 : ∀ (D : Derivation k L L) (b : Fin p), ∑ a, M b a * D (algebraMap K L (τ a)) =
      ∑ i, c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i))) (h4 : M' * Mᵀ = 1)
    (h5 : ∀ i (I : Fin m → Fin p), algebraMap K L (aux_sym_62 τ i) * aux_decl_828 π (fun t => M' (I t)) ∈ O) : derivationMatrixAlgHomDef k O Z τ π :=
  ⟨Fintype.card ι, fun i => z ((Fintype.equivFin ι).symm i), fun b i => c b ((Fintype.equivFin ι).symm i), M, M',
    fun _ => h1 _, fun b _ => h2 b _, fun D b => (h3 D b).trans ((Fintype.equivFin ι).symm.sum_comp
      fun i => c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i))).symm, h4, h5⟩

theorem aux_decl_21 (o : AuxStruct3) (nd : algHomComapDef_7) (k K : Type) [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (ci : derivationMatrixCoeffDef k (AlgebraicClosure K)) (s' N n d a' b' : ℕ) (F : aux_sym_6570 s' N K) (𝒯 : Set (Set K)) (a0 : 0 < a') (aux_sym_3389 : 0 < b')
    (aux_sym_6514 : AuxNs2921 n d a' b' F) (fin : 𝒯.Finite)
    (mod : ∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over k O → T ⊆ O → auxDef_105 (N - (n + 1)) d O F) :
    ∃ (p m : ℕ) (τ : Fin p → K) (π : (Fin m → Fin p) → K) (g : GL (Fin N) (AlgebraicClosure K)),
      AlgebraicIndependent k τ ∧ π ≠ 0 ∧
      (∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
        ((aux_sym_6299 g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∧
      ∀ O : ValuationSubring K, Over k O → derivationSumDef_8 k O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π := by
  have aux_sym_6682 := o.aux_sym_6299 s' N
  have sl := o.aux_sym_854
  have aux_sym_1102 := ((o.fld_484 s' N n d a' b' K F).2 _ (algebraMap K (AlgebraicClosure K))).2 aux_sym_6514
  have aux_sym_8722 := (o.fld_484 s' N n d a' b' _ _).1 aux_sym_1102
  obtain ⟨p, τ, g1, aux_sym_8671, ind, s1, hD⟩ := o.base s' N (N - (n + 1)) d k K F aux_sym_8722.2.2
  obtain ⟨q, g, hs, hO⟩ := o.aux_sym_4809 s' N (N - (n + 1)) d k K F 𝒯 aux_sym_6514.aux_sym_3079 fin mod
  have h_step_45547 := (aux_sym_8722.1 g1).1
  clear aux_sym_8722 aux_sym_1102
  generalize map (algebraMap K (AlgebraicClosure K)) F = aux_sym_3875 at s1 hD hs hO h_step_45547 ⊢
  have alg : ∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
      ((aux_sym_6299 g1.val aux_sym_3875).coeff α) := fun α => ((o.aux_sym_7306 k _).1 _ _).2 fun D h => by
    rw [← ((aux_sym_6682 _ (aux_sym_6299 g1.val aux_sym_3875)).2.2.2.2.2.2.2.2.2 k D).1 α, (hD D).1 fun a => h _ ⟨a, rfl⟩]
    rfl
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · refine ⟨0, 0, τ, fun _ => 1, g1, ind, fun z => one_ne_zero (congrFun z Fin.elim0), alg, fun O _ =>
      ⟨0, Fin.elim0, fun a => a.elim0, fun i => i.elim0, fun _ a => a.elim0, fun i I => ?_⟩⟩
    have e : aux_sym_62 τ i = 1 := Fin.cases (motive := fun i => aux_sym_62 τ i = 1) rfl (fun a => a.elim0) i
    rw [e, one_mul]
    unfold aux_decl_828
    exact sum_mem fun _ _ => mul_mem O.one_mem (prod_mem fun t _ => t.elim0)
  have e : ∀ j, aux_sym_6299 (g1⁻¹ * g j).val (aux_sym_6299 g1.val aux_sym_3875) = aux_sym_6299 (g j).val aux_sym_3875 := fun j => by
    rw [(aux_sym_6682 _ aux_sym_3875).2.1, ← Units.val_mul, mul_inv_cancel_left]
  obtain ⟨m, π, h_step_47251, core⟩ := ci s' N n d a' b' p (Fin q) (fun a => algebraMap K _ (τ a)) (aux_sym_6299 g1.val aux_sym_3875)
    (fun j => g1⁻¹ * g j) a0 aux_sym_3389 p0
    (ind.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective) h_step_45547
    (fun D Y h => (hD D).2 ((sl s' N k _ ⊤ aux_sym_3875 g1 aux_sym_8671 s1 fun _ => ValuationSubring.mem_top _).2.2 D Y h))
    fun D h => ⟨(hD D).1 h, fun j => by
      obtain ⟨I, hI⟩ := hs j
      have t : auxDef_33 k ⊤ (aux_sym_6299 g1.val aux_sym_3875) (g1⁻¹ * g j) I :=
        ⟨fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩, by rw [e]; exact hI.2⟩
      exact (sl s' N k _ ⊤ _ _ I t fun _ => ValuationSubring.mem_top _).2.1 D ((hD D).1 h)⟩
  simp only [e, aux_eq_lem_5156] at core
  obtain ⟨r, f, aux_sym_1305, hn⟩ := nd k K p m τ π h_step_47251
  refine ⟨p, r, τ, f, g1, ind, aux_sym_1305, alg, fun O aux_sym_7136 => hn O _ ?_⟩
  rintro O' rfl
  have h_step_20901 : Over k O' := fun a => by
    rw [IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
    exact aux_sym_7136 a
  obtain ⟨⟨y, M, M', v1, v2, v3⟩, c2⟩ := core O' h_step_20901
  by_cases hT : ∃ T ∈ 𝒯, T ⊆ O'.comap (algebraMap K (AlgebraicClosure K))
  · obtain ⟨j, good, q', z, hz, hc⟩ := hO O' h_step_20901 hT
    obtain ⟨α, M₁, M₂, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := c2 j good
    choose c c1 aux_sym_10146 using hc
    refine of_derivation_matrix_lem_7 z (fun b => c (α b)) M₁ M₂ (fun l => ⟨fun z0 => ?_, fun _ => hz l⟩) (fun b => c1 (α b))
      (fun D b => (aux_sym_2416 D b).trans (aux_sym_10146 (α b) D)) aux_sym_3055 aux_sym_9490
    have h := hz l
    rw [z0, map_zero] at h
    exact zero_ne_one h
  · choose q' z c c1 aux_sym_10146 using fun b => o.fld_997 k K O' (y b) h_step_20901
    refine of_derivation_matrix_lem_7 (ι := Σ b, Fin (q' b)) (fun x => z x.1 x.2) (fun b x => if x.1 = b then c x.1 x.2 else 0) M M'
      (fun x => ⟨(c1 x.1 x.2).1, fun h => absurd h hT⟩) (fun b x => ?_)
      (fun D b => ((v2 D b).trans (aux_sym_10146 b D)).trans (aux_sym_7409 c
        (fun b l => D (algebraMap K _ (z b l)) / algebraMap K _ (z b l)) b)) v1 v3
    split_ifs
    · exact (c1 x.1 x.2).2
    · exact O'.zero_mem

theorem of_intermediate_field_lem_43 {L : Type} [Field L] (i i' : Algebra ℚ L) (S : Set L) (x : L)
    (h : letI := i; IsAlgebraic (IntermediateField.adjoin ℚ S) x) :
    letI := i'; IsAlgebraic (IntermediateField.adjoin ℚ S) x := by
  obtain rfl : i = i' := Subsingleton.elim _ _
  exact h

end IntermediateFieldDerivationNs22

theorem aux_lem_32184 : AuxStruct3 → derivationMatrixCoeffDef_2 → algHomComapDef_7 → intermediateFieldAlgHomCoeffDef := by
  intro o ci nd s N n d a b K _ _ F 𝒯 a0 aux_sym_3389 aux_sym_6514 fin mod
  obtain ⟨p, m, τ, π, g, h1, h2, h3, h4⟩ := IntermediateFieldDerivationNs22.aux_decl_21 o nd ℚ K (IntermediateFieldDerivationNs22.aux_lem_8806 ci _ _) s N n d a b F 𝒯 a0 aux_sym_3389 aux_sym_6514 fin mod
  exact ⟨p, m, τ, π, g, h1, h2, fun α => IntermediateFieldDerivationNs22.of_intermediate_field_lem_43 _ _ _ _ (h3 α), h4⟩

end aux_sym_7646
