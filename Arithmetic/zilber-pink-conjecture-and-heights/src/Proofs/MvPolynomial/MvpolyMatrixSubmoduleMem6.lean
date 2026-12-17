import Proofs.Matrix.MatrixTraceSubmodule2
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_6091
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14)
open MvPolynomial (eval)
open aux_sym_9078.aux_sym_10572
open aux_sym_9078.aux_sym_5475 (AuxStruct325)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (aux_sym_953 G d e)} {Γ : Subgroup (aux_sym_5458 G)}

theorem aux_mem_lem_1668 (aux_sym_5150 : aux_sym_5475.auxDef_7665) (ht : auxDef_4982) (aux_sym_9236 : aux_sym_5475.aux_sym_10644) (hc : MvpolySubgroupComplexStruct6 h S Γ) (cn : IsConnected S) (X : AuxStruct325 S Γ g)
    (Λ : Set (aux_decl_822 g ℤ)) (hΛ : ∀ γ : Γ, ∀ y ∈ Λ, auxDef_6169 (X.π γ) * y * auxDef_6169 (X.π γ)⁻¹ ∈ Λ) : ∀ p ∈ S, ∀ q ∈ S,
      Stab (aux_sym_4596 (aux_sym_10930 (X.pr p.2.1) - aux_sym_10930 (X.pr q.2.1)) (aux_sym_10930 (X.pr p.2.1) - aux_sym_10930 (X.pr q.2.1))) Λ := by
  intro p hp q hq
  obtain ⟨R, r1, r2⟩ := aux_sym_5150 g
  obtain ⟨R', t1, t2⟩ := ht g _ R
  let s := Equiv.prodComm (aux_sym_8611 g) (aux_sym_8611 g)
  replace r1 : ∀ γ, R.ρ γ = auxDef_6169 γ := fun γ => ext_iff_mulVec.2 fun x =>
    (r1 γ (of (Function.curry x))).trans (aux_sym_4640 (.refl _) _ _ _).symm
  replace r2 : ∀ a, R.aux_sym_9310 a = aux_decl_677 a := fun a => ext_iff_mulVec.2 fun x => (r2 a (of (Function.curry x))).trans (by
    have u := aux_sym_4640 (.refl _) a 1 (of (Function.curry x))
    have v := aux_sym_4640 (.refl _) 1 a (of (Function.curry x))
    rw [transpose_one, mul_one] at u
    rw [one_mul] at v
    exact ((sub_mulVec _ _ _).trans (congrArg₂ _ u v)).symm)
  let Φ : ((aux_sym_8611 g × aux_sym_8611 g) × aux_sym_8611 g × aux_sym_8611 g → ℝ) →ₗ[ℝ] aux_decl_822 g ℝ := ⟨⟨fun t => of fun a b => t (a, s b), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine fun y hy => aux_lem_20155 _ hy ?_
  rintro _ ⟨y, hy, rfl⟩
  have k := aux_sym_9236 G d e h S Γ hc cn g X _ R'
    (.span ℤ ((fun (y : aux_decl_822 g ℤ) e => y e.1 (s e.2)) '' Λ)) (fun γ b hb => aux_lem_20155 (mulVecLin (R'.ρ (X.π γ))) hb (by
      rintro _ ⟨y, hy, rfl⟩
      have hγ := hΛ γ y hy
      generalize X.π γ = δ at hγ ⊢
      refine Submodule.subset_span ⟨_, hγ, (aux_sym_4640 s _ _ y).symm.trans ?_⟩
      rw [mulVecLin_apply, t1, r1]
      congr 2
      ext a b
      simp [auxDef_6169, s, mul_comm])) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩)
  generalize X.pr p.2.1 = v₁ at k ⊢
  generalize X.pr q.2.1 = v₂ at k ⊢
  replace k := aux_lem_20155 (p := submoduleDef_133 Λ) Φ k (by
    rintro _ ⟨b, hb, rfl⟩
    change (Φ.toAddMonoidHom.comp ((Int.castAddHom ℝ).compLeft _)) b ∈ submoduleDef_133 Λ
    induction hb using Submodule.span_induction with
    | mem x a => obtain ⟨y, hy, rfl⟩ := a; exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ u v => rw [map_add]; exact add_mem u v
    | smul c a _ u => rw [map_zsmul]; exact zsmul_mem u c)
  rw [t2, r2] at k
  generalize aux_sym_10930 v₁ - aux_sym_10930 v₂ = a at k ⊢
  have u := aux_sym_4640 s (aux_decl_677 a) 1 (aux_sym_7674 y)
  have v := aux_sym_4640 s 1 (-aux_decl_677 a) (aux_sym_7674 y)
  rw [transpose_one, submatrix_one_equiv, mul_one] at u
  rw [show (-aux_decl_677 a)ᵀ.submatrix s s = aux_decl_677 a by ext x z; simp [aux_decl_677, s, Matrix.one_apply, eq_comm], one_mul, mul_neg] at v
  erw [add_mulVec, u, v] at k
  exact (sub_eq_add_neg (aux_decl_677 a * aux_sym_7674 y) (aux_sym_7674 y * aux_decl_677 a)).symm.subst (motive := (· ∈ submoduleDef_133 Λ)) k

theorem aux_eq_lem_3285 (aux_sym_725 : aux_sym_5475.aux_sym_8014) (mon : aux_sym_5475.auxDef_11167) (aux_sym_4147 : aux_sym_5475.subgroupComplexDef_7) (aux_sym_10256 : aux_sym_3740) (hc : MvpolySubgroupComplexStruct6 h S Γ) (cn : IsConnected S)
    (X : AuxStruct325 S Γ g) : ∃ Z : AuxNs196 g ℝ, (∀ γ : Γ, auxDef_13176 ℝ (X.π γ) Z = Z) ∧
      ∀ p ∈ S, aux_sym_5475.subgroupFinsetSumDef X.π.range (aux_sym_10930 (X.pr p.2.1) - Z) := by
  have hH : ∀ p ∈ S, X.pr p.2.1 ∈ aux_sym_7103 g := fun p a => (X.aux_sym_5420 p a).2
  obtain ⟨𝔫, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ := mon G d e h S Γ hc cn g X
  obtain ⟨p, hp⟩ := cn.1
  obtain ⟨-, nd, -, -, ⟨A, a1, a2⟩, -⟩ := aux_sym_10256 g 𝔫 (sym (X.pr p.2.1))
    ⟨hH p hp, n1, fun a ha => aux_sym_9071 _ ⟨p, hp, rfl⟩ (toR a) (Submodule.subset_span ⟨a, ha, rfl⟩)⟩
  rw [show aux_sym_822 (sym (X.pr p.2.1)) = aux_sym_10930 (X.pr p.2.1) from rfl] at a2
  replace aux_sym_6544 : ∀ q ∈ S, ∀ q' ∈ S, aux_sym_10930 (X.pr q.2.1) - aux_sym_10930 (X.pr q'.2.1) ∈ aux_sym_4713 𝔫 := fun q a q' b => aux_sym_6544 _ ⟨q, a, rfl⟩ _ ⟨q', b, rfl⟩
  have mv : ∀ γ : Γ, ∀ q ∈ S, aux_sym_10930 (X.pr (aux_sym_5466 γ.1 q.2).1) = linearMapAlgHomDef_4 ℝ (X.π γ) (aux_sym_10930 (X.pr q.2.1)) := fun γ q a =>
    (congrArg aux_sym_10930 (X.aux_sym_2144 γ q a)).trans (((aux_sym_725 g).2.2 _).2 _ (hH q a))
  have st : ∀ γ : Γ, ∀ Y ∈ aux_sym_4713 𝔫, linearMapAlgHomDef_4 ℝ (X.π γ) Y ∈ aux_sym_4713 𝔫 := fun γ Y => aux_mem_lem_1787 (X.π γ) fun x hx => by
    refine aux_sym_1186 (𝔫.comap (linearMapAlgHomDef_4 ℚ (X.π γ)).toLieHom) ?_ hx
    rintro _ ⟨q, b, rfl⟩ _ ⟨q', c, rfl⟩
    have := aux_mem_lem_1787 (X.π γ)⁻¹ (U' := {x | linearMapAlgHomDef_4 ℚ (X.π γ) x ∈ 𝔫}) (fun x hx => by
      have := aux_eq_lem_5777 ℚ (X.π γ)⁻¹ x
      rw [inv_inv] at this
      exact this.symm.subst (motive := (· ∈ 𝔫)) hx) (aux_sym_6544 _ (hc.aux_sym_940 γ.1 γ.2 q b) _ (hc.aux_sym_940 γ.1 γ.2 q' c))
    rw [mv γ q b, mv γ q' c, ← map_sub, aux_eq_lem_5777] at this
    exact this
  refine ⟨aux_sym_10930 (X.pr p.2.1) - A, fun γ => sub_eq_zero.1 (nd (linearMapAlgHomDef_4 ℝ (X.π γ) (aux_sym_10930 (X.pr p.2.1) - A) - (aux_sym_10930 (X.pr p.2.1) - A)) ?_ fun W w => ?_),
    fun q hq => aux_sym_113 (fun a ha => ((aux_sym_4147 g _).2 a (aux_sym_9878 a ha)).1) ?_⟩
  · rw [map_sub, sub_sub_sub_comm, ← mv γ p hp]
    exact sub_mem (aux_sym_6544 _ (hc.aux_sym_940 γ.1 γ.2 p hp) p hp) (sub_mem (st γ A a1) a1)
  · rw [sub_mul, trace_sub, trace_eq_lem_2, (a2 W w).2, ← map_inv, (a2 _ (st γ⁻¹ W w)).2, sub_zero]
  · rw [← sub_add]; exact add_mem (aux_sym_6544 q hq p hp) a1

theorem aux_lem_3141 (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_725 : aux_sym_5475.aux_sym_8014) (aux_sym_3338 : complexDef_123) (aux_sym_5150 : aux_sym_5475.auxDef_7665) (ht : auxDef_4982) (aux_sym_9236 : aux_sym_5475.aux_sym_10644) (mon : aux_sym_5475.auxDef_11167)
    (aux_sym_4147 : aux_sym_5475.subgroupComplexDef_7) (aux_sym_10256 : aux_sym_3740) (hc : MvpolySubgroupComplexStruct6 h S Γ) (cn : IsConnected S) (X : AuxStruct325 S Γ (g + g)) (ρ : Bool → Γ →* aux_sym_5458 g)
    (aux_sym_3452 : (∀ p ∈ S, ∃ v, X.pr p.2.1 = auxDef_4909 v) ∧ ∀ γ : Γ, (X.π γ).1 = auxDef_4856 fun j => (ρ j γ).1)
    (aux_sym_9157 : ∀ γ : Γ, AuxNs1940 4 (X.π γ).1 1) : AuxStruct302 ρ ((fun p j => sym (auxDef_10143 j (X.pr p.2.1))) '' S) := by
  have hH : ∀ p ∈ S, X.pr p.2.1 ∈ aux_sym_7103 (g + g) := fun p a => (X.aux_sym_5420 p a).2
  obtain ⟨aux_sym_8407, -, aux_sym_6691, b⟩ := aux_sym_3338 g
  choose π hπ using aux_sym_8407
  have aux_sym_9412 : ∀ j, Function.Injective (aux_sym_180 j : aux_sym_8611 g → _) := fun j =>
    Sum.map_injective.2 ⟨fun _ _ e => (aux_lem_20930.1 e).2, fun _ _ e => (aux_lem_20930.1 e).2⟩
  have aux_sym_2167 : ∀ p ∈ S, (X.pr p.2.1) = auxDef_4909 fun j => auxDef_10143 j (X.pr p.2.1) := fun p a => by
    obtain ⟨v, x⟩ := aux_sym_3452.1 p a; simp only [x, (b v).1]
  have B := fun p a => (b _).2 fun j => aux_sym_6691 j (hH p a)
  have aux_sym_6023 : ∀ p ∈ S, ∀ j, aux_sym_8534 (aux_sym_180 j) (aux_sym_10930 (X.pr p.2.1)) (aux_sym_822 (sym (auxDef_10143 j (X.pr p.2.1)))) := fun p a j =>
    ((congrArg aux_sym_10930 (aux_sym_2167 p a)).trans (B p a).2.1).symm ▸ aux_lem_12074 (fun j => aux_sym_10930 (auxDef_10143 j (X.pr p.2.1))) j
  have h_step_55896 : ∀ (γ : Γ) j, aux_sym_8534 (aux_sym_180 j) (X.π γ).1 (ρ j γ).1 := fun γ j => (aux_sym_3452.2 γ).symm ▸ aux_lem_12074 _ j
  have bi : ∀ (γ : Γ) j, aux_sym_8534 (aux_sym_180 j) ((X.π γ)⁻¹).1 ((ρ j γ)⁻¹).1 := fun γ j => by
    rw [← map_inv, ← map_inv]; exact h_step_55896 γ⁻¹ j
  have h_step_33566 : ∀ (γ : Γ) j, aux_sym_8534 (aux_sym_180 j) (aux_sym_2041 ℝ (X.π γ)) (aux_sym_2041 ℝ (ρ j γ)) := fun γ j => by
    rw [aux_sym_2041, aux_sym_3452.2 γ, aux_eq_lem_5206 Int.cast Int.cast_zero]; exact aux_lem_12074 _ j
  have aux_sym_5053 : ∀ (γ : Γ) j Z, (auxDef_13176 ℝ (X.π γ) Z).submatrix (aux_sym_180 j) (aux_sym_180 j) = auxDef_13176 ℝ (ρ j γ) (Z.submatrix (aux_sym_180 j) (aux_sym_180 j)) := fun γ j Z => by
    rw [auxDef_13176, auxDef_13176, ← map_inv, ← map_inv, ← (h_step_33566 γ j).aux_sym_73 (aux_sym_9412 j), ← (h_step_33566 γ⁻¹ j).r (aux_sym_9412 j)]
  have aux_sym_8407 : ∀ j, aux_sym_8534 (aux_sym_180 j) (1 : AuxNs196 (g + g) ℝ) 1 := fun j => (matrixAlgHomDef_2 g ℝ).map_one ▸ aux_lem_12074 1 j
  refine ⟨?_, ?_, cn.2.image _ (continuousOn_pi.2 fun j => ?_), fun j γ p q => ?_, fun i j Λ hΛ => ?_, fun j => ?_⟩
  · rintro _ ⟨p, a, rfl⟩ j; exact aux_sym_6691 j (hH p a)
  · rintro γ _ ⟨p, a, rfl⟩
    refine ⟨_, hc.aux_sym_940 γ γ.2 p a, funext fun j => Eq.trans (congrArg sym ?_) (aux_eq_lem_5690 aux_sym_4350 _ (aux_sym_6691 j (hH p a))).symm⟩
    exact (congrArg (auxDef_10143 j) ((X.aux_sym_2144 γ p a).trans ((congrArg _ (aux_sym_2167 p a)).trans ((B p a).2.2.1 _ _ (aux_sym_3452.2 γ))))).trans ((b _).1 j)
  · simp only [← hπ]
    exact ((linearMapDef_78 g).continuous_of_finiteDimensional.comp (π j).continuous).comp_continuousOn fun p a =>
      (ContinuousAt.comp (f := fun p : aux_sym_953 G d e => p.2.1) (X.aux_sym_5420 p a).1.continuousAt (by fun_prop)).continuousWithinAt
  · simpa [← (h_step_55896 γ j).1, Matrix.one_apply, (aux_sym_9412 j).eq_iff] using aux_sym_9157 γ (aux_sym_180 j p) (aux_sym_180 j q)
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have aux_sym_4725 := fun j => (aux_sym_9412 j).prodMap (aux_sym_9412 j)
    have aux_sym_10261 := fun j => ((((aux_sym_6023 p hp j).aux_sym_60 (aux_sym_6023 q hq j)).aux_sym_6806 (aux_sym_8407 j)).aux_sym_60 ((aux_sym_8407 j).aux_sym_6806 ((aux_sym_6023 p hp j).aux_sym_60 (aux_sym_6023 q hq j)).T))
    let Ψ : aux_decl_822 (g + g) ℝ →ₗ[ℝ] aux_decl_822 g ℝ :=
      ⟨⟨fun t => t.submatrix (Prod.map (aux_sym_180 j) (aux_sym_180 j)) (Prod.map (aux_sym_180 i) (aux_sym_180 i)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    refine fun y hy => aux_lem_20155 _ hy ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y' : aux_decl_822 (g + g) ℤ, y'.submatrix (Prod.map (aux_sym_180 j) (aux_sym_180 j)) (Prod.map (aux_sym_180 i) (aux_sym_180 i)) = y :=
      ⟨of fun a b => Function.extend (Prod.map (Prod.map (aux_sym_180 j) (aux_sym_180 j)) (Prod.map (aux_sym_180 i) (aux_sym_180 i))) (fun x => y x.1 x.2) (fun _ => 0) (a, b),
        Matrix.ext fun a b => ((aux_sym_4725 j).prodMap (aux_sym_4725 i)).extend_apply (fun x => y x.1 x.2) (fun _ => 0) (a, b)⟩
    have k := (Submodule.span_le (p := (submoduleDef_133 Λ).comap Ψ)).2 (by rintro _ ⟨y, a, rfl⟩; exact Submodule.subset_span ⟨_, a, rfl⟩)
      (aux_mem_lem_1668 aux_sym_5150 ht aux_sym_9236 hc cn X {y | y.submatrix (Prod.map (aux_sym_180 j) (aux_sym_180 j)) (Prod.map (aux_sym_180 i) (aux_sym_180 i)) ∈ Λ} (fun γ y c => by
        have := hΛ γ _ c
        rw [← map_inv, auxDef_6169, auxDef_6169, ← ((h_step_55896 _ j).aux_sym_6806 (bi _ j).T).aux_sym_73 (aux_sym_4725 j), ← ((h_step_55896 _ i).aux_sym_6806 (bi _ i).T).r (aux_sym_4725 i)] at this
        rw [← map_inv]
        exact this) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩))
    exact (congrArg₂ (· - ·) ((aux_sym_10261 j).aux_sym_73 (aux_sym_4725 j) _ _) ((aux_sym_10261 i).r (aux_sym_4725 i) _ _)).subst (motive := (· ∈ submoduleDef_133 Λ)) k
  · obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := aux_eq_lem_3285 aux_sym_725 mon aux_sym_4147 aux_sym_10256 hc cn X
    refine ⟨Z.submatrix (aux_sym_180 j) (aux_sym_180 j), fun γ => by rw [← aux_sym_5053, aux_sym_7014 γ], ?_⟩
    rintro U hU _ ⟨p, hp, rfl⟩ x hx
    obtain ⟨s, c, u, v⟩ := aux_sym_619 p hp
    let Ψ : AuxNs196 (g + g) ℝ →ₗ[ℝ] AuxNs196 g ℝ := ⟨⟨fun t => t.submatrix (aux_sym_180 j) (aux_sym_180 j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have t := aux_lem_12074 (fun _ => x) j
    have k : Ψ _ ∈ U := (v (auxDef_4856 fun _ => x)).symm ▸ sum_mem (S := U.comap Ψ) fun γ a => Submodule.smul_mem _ _ (by
      obtain ⟨δ, rfl⟩ := u γ a
      exact ((aux_sym_5053 δ j _).trans (congrArg _ t.1)).symm.subst (motive := (· ∈ U)) (hU _ x hx))
    rw [← (aux_sym_6023 p hp j).1]
    exact (congrArg₂ (· - ·) (t.r (aux_sym_9412 j) _ _) (t.aux_sym_73 (aux_sym_9412 j) _ _)).subst (motive := (· ∈ U)) k

end aux_sym_2832.aux_sym_7288
