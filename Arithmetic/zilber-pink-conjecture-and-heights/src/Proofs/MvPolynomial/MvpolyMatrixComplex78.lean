import Proofs.MvPolynomial.MvpolyComplexEval8
import Proofs.General.AuxLemmas1528
import Proofs.MvPolynomial.MvpolyMatrixIdealNeZero2

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs399
open Matrix Complex MvPolynomial aux_sym_6671 AuxNs1671 AuxNs1671.aux_sym_1764 AuxNs6218
open aux_sym_2832 (co)
open aux_sym_2832.aux_sym_5475 (complexFinsetProdDef_5 aux_sym_8103)

theorem aux_decl_321 (a : AuxStruct182) (y : AuxStruct44) (d : auxDef_4049) (t : auxDef_6380) (lc : compactDef_2) (cut : AuxNs4361) : auxDef_13919 := by
  classical
  intro g r M B κ _ θ c h_step_4764 h_step_6179 𝒯 l x Δ k u M0 aux_sym_7414 aux_sym_1573 b aux_sym_1403 aux_sym_10648 aux_sym_8367 fb aux_sym_5270 aux_sym_5420 hb p m u0
  obtain ⟨G, Φ, π, aux_sym_7426⟩ := aux_sym_3431 a y d t lc (aux_sym_10669 a).aux_sym_4350 M0 aux_sym_7414 aux_sym_10648
  obtain ⟨c₀, 𝒰, c0, aux_sym_6979, un⟩ := aux_sym_4795 a y (aux_sym_10669 a) M0 aux_sym_1573 b aux_sym_1403 (aux_sym_7426.im.2 m)
  obtain ⟨U, o⟩ := un _ G Φ π aux_sym_7426 aux_sym_8367
  have h_step_55617 : ∀ c, AnalyticOnNhd ℂ (fun v => aux_sym_2838 (co M) θ (Φ v) c) G.X := fun k v m => ((o.aux_sym_5420 v m).1 k.1).mul ((o.aux_sym_5420 v m).2 k.2)
  have n0 := aux_sym_1403.ne p (aux_sym_7426.im.2 m)
  obtain ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨o.om, o.x, o.aux_sym_1794, o.conn⟩
  clear o un aux_sym_10648
  generalize aux_sym_2838 (co M) θ = Θ at *
  generalize aux_sym_179 l x = W at *
  have i : ∀ v ∈ G.X, Φ v ∈ W := fun v m => aux_sym_7426.im.1.le ⟨v, m, rfl⟩
  have key : ∀ k u, AnalyticOnNhd ℂ (fun v => u (Φ v)) G.X → aux_sym_5258 W Θ k u → AuxNs149 W Θ (∏ c ∈ 𝒰, X c) k u := fun k u aux_sym_5420 hb =>
    ⟨hb, aux_decl_598 (aux_sym_3407 a) aux_sym_7426 c0 m aux_sym_6979 aux_sym_9003 aux_sym_6212 aux_sym_2337 aux_sym_4882 h_step_55617 aux_sym_5420 hb.1 hb.2 complex_iff_lem_6⟩
  refine cut _ _ _ _ _ _ _ _ _ fb m (by simpa only [map_prod, eval_X] using aux_sym_6979.2) n0 aux_sym_5270 (fun c => key 1 _ (h_step_55617 c) ⟨fun _ _ _ _ s e => by simp [e], 1,
    fun x _ => by simpa using norm_le_pi_norm (Θ x) c⟩) (fun L h => key k _ (fun v m => (aux_sym_5420 _ Φ v (aux_sym_7426.aux_sym_5420 v m).1
      ((G.op.eventually_mem m).mono i)).add (aux_sym_2832.aux_sym_5475.P.complex_analytic_of_mvpoly_lem_9 (analyticAt_pi_iff.2 fun c => h_step_55617 c v m) L))
        ⟨fun x j x' j' s e => by simp only [hb.1 x j x' j' s e, e, aux_decl_721 h, mul_add], ?_⟩) u0
  obtain ⟨⟨C, c⟩, C', c'⟩ := And.intro hb.2 (aux_sym_4590 h)
  exact ⟨C + C', fun x j => (norm_add_le _ _).trans ((add_le_add (c x j) (c' _)).trans_eq (add_mul _ _ _).symm)⟩
end AuxNs5875.AuxNs399
