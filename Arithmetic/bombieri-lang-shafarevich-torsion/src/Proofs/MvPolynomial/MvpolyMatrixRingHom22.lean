import Proofs.General.AuxLemmas161
import Proofs.MvPolynomial.MvpolyRingHomComplex10
set_option autoImplicit false

open MvPolynomial aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701

theorem aux_sym_1626 (o : AuxStruct47) : auxDef_5036 fun _ J _ _ _ D => complexNormDef_21 J D.ϑ := by
  intro σ J J' _ _ D hD p U G G' P hc G₂ P₂ hc₂ aux_sym_10448 y hy j v
  have h := fun t ht => hD (G' t) (o.aux_sym_9015 _ _ _ _ 0 0 J' U G' hc.top t ht)
  obtain ⟨pj, h1, h2⟩ := h y hy
  obtain ⟨b, -, ι, -, -, e⟩ := h1 _ rfl
  choose μ hμ using fun i => (o.aux_sym_9640.2 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top
    (fun t ht => (h t ht).1) y hy (v i)).1
  have q : D.Ω (G' y) (P₂ y) = D.Ω (G' y) (P y) := _root_.funext fun x => by
    obtain ⟨a, ha⟩ := (pj.aux_sym_5811 _).1 ((D.Z (G' y)).aux_sym_5811 x) x (mem_chart_source _ x)
    have u := ha.2.self_of_nhds
    have on := (o.AuxNs3458 _ _ (G' y) _).1.2 u.2.1
    obtain ⟨β, hβ⟩ := ((hc.patch y hy).aux_sym_8060 ℂ (RingHom.id ℂ) _ on).1
    obtain ⟨β', hβ'⟩ := ((hc₂.patch y hy).aux_sym_8060 ℂ (RingHom.id ℂ) _ on).1
    have t := (((h2 (G₂ y) (P₂ y) (hc₂.patch y hy)).1.2 _ a x β' ((D.Z (G' y)).aux_sym_5811 x) ha hβ').trans
      (aux_sym_10448 y hy ℂ (RingHom.id ℂ) _ on β β' hβ hβ' _ fun i => ((o.AuxNs3458 _ _ (G' y) _).2.1 u.2.1 _).2
        ((u.2.2.2 _).2 ⟨0, Pi.single (finProdFinEquiv i) 1, by rw [zero_smul, zero_add]; rfl⟩))).trans
      ((h2 (G y) (P y) (hc.patch y hy)).1.2 _ a x β ((D.Z (G' y)).aux_sym_5811 x) ha hβ).symm
    rwa [detComplexDef_3, detComplexDef_3, ((o.D1 _ _).2.1 x).1, aux_sym_5247.aux_eq_lem_13004, Matrix.det_one, one_mul, one_mul,
      OpenPartialHomeomorph.left_inv _ (mem_chart_source _ x)] at t
  rw [aux_sym_333, aux_sym_333, e (P y) j _ μ hμ, e (P₂ y) j _ μ hμ, q]

end aux_sym_7646.aux_sym_8701

namespace aux_sym_7646
open aux_sym_8701

theorem aux_sym_3543 : complexDef_233 := by
  have R := aux_lem_28985
  have o := aux_lem_24337
  have aux_sym_7014 := R.aux_sym_10725 o
  have aux_sym_619 := R.aux_sym_8426 o aux_sym_7014
  have aux_sym_6603 := R.aux_sym_7910 o (R.fld_1018 o R.aux_sym_8455) (R.AuxNs4912 o R.aux_sym_8455)
  have h_step_28937 := R.AuxNs6908 o R.aux_sym_8455
  have q : AuxStruct109 := ⟨o, R.aux_sym_8455, aux_sym_7014, aux_sym_619, aux_sym_6603, R.AuxNs2366 o aux_sym_6603, R.AuxNs2307 o, R.AuxNs674 o R.aux_sym_8455, R.AuxNs760 o aux_sym_7014 aux_sym_619, R.AuxNs6690 o h_step_28937 (R.AuxNs4480 o h_step_28937)⟩
  intro N n d
  obtain ⟨u, u', hl⟩ := R.fld_1302 q N n d
  refine ⟨u, u', fun σ J J' _ _ hN hn hd => ?_⟩
  obtain ⟨D, hD⟩ := R.aux_sym_8725 o aux_sym_7014 aux_sym_619 σ J J'
  obtain ⟨κ, hκ⟩ := aux_lem_2728 (σ.r * σ.n) σ.N' σ.d' J' D.θ ⟨D.m, D.𝒢, D.Z, D.ε, D.K, fun G' hG => ⟨(hD G' hG).1,
    fun k hk => let ⟨b, ι, _, h1, h2, _⟩ := (hD G' hG).2.1 k hk; ⟨b, ι, h1, h2⟩⟩⟩ 0 0
  have a := R.AuxNs2739 q σ J J' D hD
  have b := R.AuxNs1971 q σ J J' D hD
  have e := R.AuxNs3389 q σ J J' D hD
  exact ⟨κ, D.θ, D.ϑ, D.ν, hκ, ⟨a.1, e.1, a.2.1, a.2.2, b.1, b.2, e.2, hl σ J J' D hD hN hn hd, R.aux_sym_4603 q σ J J' D hD,
    R.AuxNs6787 q σ J J' D hD⟩, aux_sym_1626 o σ J J' D hD⟩

end aux_sym_7646
