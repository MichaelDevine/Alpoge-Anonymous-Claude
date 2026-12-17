import Proofs.Scheme.SchemeNumberFieldMvpoly10
import Proofs.MvPolynomial.MvpolyMatrixDetNeZero14

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace AuxNs1671.AuxNs693
open aux_sym_6671 MvPolynomial Finset
theorem _root_.AuxNs5269.aux_lem_24482 {aux_sym_6518 : ℕ} (lb : AuxNs5269.aux_sym_1288 aux_sym_6518) (a : AuxStruct182) (x : AuxStruct44) (wp : aux_sym_2902.complexProdDef_12) (wz : aux_sym_2902.complexDef_113) (st : aux_sym_9078.mvpolySubgroupComplexDef_13) (aux_sym_4350 : aux_sym_9078.aux_sym_5475.aux_sym_2033) (aux_sym_9701 : aux_sym_9078.aux_sym_5475.complexDef_634) (aux_sym_4243 : aux_sym_2281.auxDef_12162) :
    AuxNs5269.auxDef_7684 aux_sym_6518 := fun g M ⟨m0, l⟩ r 𝔲 𝒟 aux_sym_9946 B κ _ θ 𝒯 b W c => by
  classical
  obtain ⟨_, _, G⟩ := lb.good g M ⟨m0, l⟩
  obtain ⟨Λ, k, n, H, t, ht, H0, w⟩ := aux_sym_2902.AuxNs2056.aux_sym_7131 a.G.f.fld_1605 st a.G.f.fld_2362 aux_sym_4350 aux_sym_9701 aux_sym_4243 x.aux_sym_4794 x.lv B.aux_sym_10830 aux_sym_9946 G.aux_sym_5190
  obtain ⟨k', w'⟩ := aux_sym_2902.AuxNs2664.aux_exists_lem_339 x.loc b m0 aux_sym_9946
  obtain ⟨_, w⟩ := wp _ _ _ _ B.aux_sym_10405 _ _ _ _ _ _ _ _ _ w w'
  obtain ⟨T, s, e⟩ := wz _ _ _ _ _ _ w W ⟨c.1, Set.Subset.antisymm (fun _ ⟨γ, u, v⟩ => c.2.le ⟨γ, ((x.lv _ 3).1 γ).2 ((((x.lv _ M).1 γ).1 u).imp_right
    fun o i j => (Int.natCast_dvd_natCast.2 aux_sym_9946).trans (o i j)), v⟩)
    fun z u => ⟨1, one_mem _, z, u, by simp [aux_sym_47]⟩⟩
  have X : ∀ q ∈ B.X r, B.π (aux_sym_2832.aux_sym_358 q.1) ∈ B.aux_sym_9779.X := fun q u => B.aux_sym_10830.2.2.2.2.1.1 u.1.2
  refine ⟨{f ∈ _ | ∀ q ∈ B.X r, B.aux_decl_311 q ∈ W → f q = 0}, Set.sep_subset _ _, Set.ext fun p => and_congr_right fun u =>
    ⟨fun v f o => o.2 p u v, fun v => e.ge ⟨(B.aux_sym_10405.2.1 _ _).2 ⟨X p u, u.2⟩, fun f o => ?_⟩⟩⟩
  obtain ⟨d, P, hP, -, rfl⟩ := s o
  obtain ⟨γ, m, aux_sym_6713, g1⟩ := 𝒟.gen p.1 u.1 (univ.image fun c => Finsupp.single (none, c) 1) (by
    simp [aux_sym_2832.sumDef_207, aux_sym_2832.aux_sym_317])
  choose j hj using fun c => g1 _ (mem_image_of_mem _ (mem_univ c))
  obtain ⟨i₀, i0⟩ := Function.ne_iff.1 (b.model.ne _ u.2)
  obtain ⟨a₀, a0⟩ := Function.ne_iff.1 (𝒟.model.ne _ u.1)
  have aux_sym_5336 : ∀ q ∈ B.X r, ∀ c, ∏ l, 𝒟.θ q.1 (j c l) = aux_sym_9078.aux_sym_9136 M (aux_sym_2832.aux_sym_358 q.1) c * γ.prod fun k e => aux_sym_2832.co M q.1 k ^ e := fun q u c => by
    rw [← (((a.b.hB1 g r).1 _ u.1).2.2.2 M (none, c)).2]
    exact (Finsupp.prod_finsetSum_index (fun _ => pow_zero _) fun _ => pow_add _).trans (by
      rw [← hj, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _]; simp)
  have aux_sym_5555 : ∀ q ∈ B.X r, (H (B.π (aux_sym_2832.aux_sym_358 q.1)) ^ k') ^ d * eval (AuxNs6218.aux_sym_2838 𝒟.θ θ q) (aeval (fun I : (Fin k' → Fin n → _) × (Fin k → κ) =>
      ((∏ i, ∏ l, ∏ o, .X (j (I.1 i l) o, i₀)) * ∏ i, .X (a₀, I.2 i) : MvPolynomial _ ℂ)) P) =
      ((((γ.prod fun k e => aux_sym_2832.co M q.1 k ^ e) * θ q.2 i₀ ^ m) ^ n) ^ k' * 𝒟.θ q.1 a₀ ^ k) ^ d * eval (aux_sym_2902.aux_sym_2838 B.e (fun x (I : Fin k' → Fin n → _) =>
        ∏ i, H x * ∏ l : Fin n, aux_sym_9078.aux_sym_9136 M (t x) (I i l)) (fun x (I : Fin k → κ) => ∏ i, θ x (I i)) (B.aux_decl_311 q)) P := fun q u => by
    rw [show ∀ x G, eval x (aeval G P) = eval (fun I => eval x (G I)) P from fun _ _ => eval₂Hom_bind₁ _ _ _ _, ← aux_sym_4595 hP, ← aux_sym_4595 hP]
    refine congrArg (eval · P) (funext fun I => ?_)
    simp [AuxNs6218.aux_sym_2838, aux_sym_2902.aux_sym_2838, AuxNs6218.aux_decl_311, aux_sym_2902.aux_sym_297, prod_mul_distrib, aux_sym_5336 q u, show (t fun i => B.π (aux_sym_2832.aux_sym_358 q.1) i) = aux_sym_2832.aux_sym_358 q.1 from ht _ u.1.2]
    ring
  generalize hQ : (aeval _ P : MvPolynomial (Fin 𝒟.n × κ) ℂ) = Q at aux_sym_5555
  have q0 : eval (AuxNs6218.aux_sym_2838 𝒟.θ θ p) Q = 0 := v (fun q => eval (AuxNs6218.aux_sym_2838 𝒟.θ θ q) Q) ⟨⟨_, Q, hQ ▸ hP.aeval _ fun I => (aux_lem_8 fun _ => aux_lem_8 fun _ =>
    aux_lem_8 fun _ => isHomogeneous_X _ _).mul (aux_lem_8 fun _ => isHomogeneous_X _ _), fun _ => trivial, rfl⟩, fun q u z => (mul_eq_zero.1
      ((aux_sym_5555 q u).trans (mul_eq_zero_of_right _ ((e.le z).2 _ o)))).resolve_left (pow_ne_zero _ (pow_ne_zero _ (H0 _ (X q u))))⟩
  exact (mul_eq_zero.1 ((aux_sym_5555 p u).symm.trans (mul_eq_zero_of_right _ q0))).resolve_left (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _
    (pow_ne_zero _ (mul_ne_zero (prod_ne_zero_iff.2 fun k v => pow_ne_zero _ (aux_sym_6713 k v)) (pow_ne_zero _ i0)))) (pow_ne_zero _ a0)))
end AuxNs1671.AuxNs693
end
