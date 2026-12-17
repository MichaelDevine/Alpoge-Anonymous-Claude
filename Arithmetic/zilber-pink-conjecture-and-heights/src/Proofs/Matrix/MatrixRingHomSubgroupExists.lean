import Proofs.Matrix.MatrixRingHomAlgHom11
import Proofs.Derivation.DerivationPolyMatrix2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_3000.Q
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.AuxNs64
open aux_sym_6671.aux_sym_3000.P hiding aux_sym_326
open aux_sym_6671.aux_sym_2902.AuxStruct26 (aux_eq_lem_7136 aux_lem_3805)
open aux_sym_6671.aux_sym_2902 (aux_sym_9930 aux_sym_3395 eq_of_ring_hom_lem_405 aux_sym_6933 aux_lem_4726 aux_lem_30736 aux_sym_6724 aux_sym_9260 auxDef_13783 aux_lem_419 aux_sym_10111)
open aux_sym_6671.AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_10349 AuxNs104 aux_sym_6058 aux_decl_38 aux_sym_79 aux_sym_326 auxDef_501 auxDef_8790 aux_sym_5458)
variable {D : AuxStruct54} {p d M N j e : ℕ} {v : aux_sym_360 p} {V : ValuationSubring ℂ} {C : D.AuxNs171} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {g g' : T.G}
  {γ γ' : aux_sym_5527 D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → aux_sym_5046 D.n ℤ} {E : aux_sym_5046 D.n ℂ} {c y y' : aux_sym_3583 D.n ℝ} {𝔱 : aux_sym_5898 D.n}

theorem exists_of_complex_lem_40 {I τ} (c : auxDef_1495 m V x I τ) {t : ℂˣ} (u : V.valuation t.1 = 1) :
    ∃ τ', auxDef_1495 m V (t • x) I τ' := by
  obtain ⟨θ, h⟩ := aux_decl_721 (aux_sym_6682 (a := fun b => (t.1⁻¹ • MvPowerSeries.X b : AuxNs30 T ℂ)) (fun b => by simp) τ) (MvPowerSeries.C t.1)
  obtain ⟨d, k, n⟩ := c.2.1
  have e : ∀ f, MvPowerSeries.constantCoeff (θ f) = T.ev (t • x) f := fun f => by
    rw [aux_sym_4924 f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [h j _ (coeff_lem_24 f j), map_mul, map_pow, aux_eq_lem_1374, c.2.2.1, MvPowerSeries.constantCoeff_C, mul_comm]; exact (coeff_lem_24 f j t x).symm
  refine ⟨θ, of_complex_lem_574 c.1 u, ⟨d, k, ?_⟩, e, fun b => by
    rw [h 1 _ (m.aux_sym_7014 _), eq_of_complex_lem_379 _ _ (c.2.2.2 b), show T.ev (t • x) _ = _ from m.aux_sym_7014 _ t x, pow_one, pow_one, add_mul, ← map_mul, mul_comm,
      mul_comm _ (MvPowerSeries.C _), ← MvPowerSeries.smul_eq_C_mul, smul_inv_smul₀ t.ne_zero]⟩
  rw [show T.ev (t • x) _ = _ from AuxNs64.P.aux_lem_22283 d I t x, map_mul, map_pow, u, one_pow, one_mul, n]
theorem aux_lem_17975 (aux_sym_2 : aux_sym_2962.aux_sym_6966) (e2 : aux_sym_2962.complexEventuallyNhdsDef_17) (aux_sym_3795 : aux_sym_2902.auxDef_306) : aux_decl_692 := by
  intro _ aux_sym_9439 aux_sym_1704 _ _ inj aux_sym_5084 tor aux_sym_9932 aux_sym_8675 aux_sym_3939 aux_sym_3081 aux_sym_1168 t1 rec h_step_39325 aux_sym_3463 h_step_43293 h_step_7974 S al D c 𝔱 aux_sym_7269 m₀ m0'
  obtain ⟨T, o, m, is⟩ := aux_sym_8097 aux_sym_9439 (S.C D)
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_sym_8675 D _ 3 T o m three_pos dvd_rfl is
  obtain ⟨x, rfl, r⟩ := aux_sym_8407 c (aux_sym_1168 D c 𝔱 aux_sym_7269).1
  obtain ⟨E, P, aux_sym_2167⟩ := aux_sym_3763 aux_sym_2 e2 aux_sym_3795 D
  obtain ⟨f1, f2⟩ := aux_sym_773 aux_sym_3939 aux_sym_3081 is r (aux_sym_1168 D _ 𝔱 aux_sym_7269).1
  have R := rec D (S.C D) _ 𝔱 ⟨S⟩ aux_sym_7269
  refine ⟨(h_step_43293 S al D _ 𝔱 aux_sym_7269).1, of_prime_lem_42 (aux_lem_18178 (aux_lem_18178 (aux_sym_3463 S al D _ 𝔱 aux_sym_7269 m₀ m0') (h_step_39325 S al D _ 𝔱 3 T o m aux_sym_7269 three_pos dvd_rfl is))
    (aux_lem_19645 (coprime_lem_3 three_pos))) fun l _ lp ⟨⟨d1, d2⟩, aux_sym_2187⟩ => of_prime_lem_42 (aux_lem_18178 (aux_lem_18178 (aux_lem_18178 (aux_lem_18178 d1 (tor D _ 𝔱 (3 * m₀) aux_sym_7269
      (by positivity))) (aux_lem_18178 (h_step_43293 S al D _ 𝔱 aux_sym_7269).2 (h_step_7974 S al D _ 𝔱 3 T o m aux_sym_7269 three_pos dvd_rfl is rfl)))
      (aux_lem_18178 (aux_lem_18178 R.1.2 R.2) (aux_lem_18178 f2 (aux_sym_9932 D _ 3 T o m three_pos dvd_rfl is _ 𝔱 l aux_sym_7269 R lp (lp.coprime_iff_not_dvd.1 aux_sym_2187.symm) d2))))
      (aux_lem_19645 (aux_lem_22987 (aux_lem_22987 (aux_lem_22987 aux_sym_6691 aux_sym_2167) (coprime_lem_3 three_pos)) (aux_lem_22987 f1 (aux_lem_24926 ((aux_sym_1704 T m m).2 x r)))))) ?_⟩
  rintro p v hp ⟨⟨⟨⟨aux_sym_9054, tr⟩, aux_sym_8248, fr⟩, ⟨rc, aux_sym_1403⟩, f2, aux_sym_10091⟩, ⟨⟨⟨G, aux_sym_6690, -, aux_sym_5404, -⟩, i⟩, aux_sym_838⟩, f1, pt⟩
  obtain ⟨δ', ty⟩ := tr _ (t1 D _ 𝔱 aux_sym_7269).1
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 ⟨_, ty.1.choose_spec⟩
  have ty' : aux_sym_6522 v (o.pr x) 𝔱 (o.mat δ) := aux_lem_24265 (Dvd.intro _ rfl) ty
  obtain ⟨I, τ₀, c₀⟩ := (inj T m v.V p G _).1 pt
  have aux_sym_7014 := (aux_eq_lem_11511 G c₀).2
  have z0 : T.ev x (m.z (I 0)) ≠ 0 := fun z => by simp [z] at aux_sym_7014
  have q : ∀ l, T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z l) = (T.ev x (m.z (I 0)))⁻¹ * T.ev x (m.z l) := fun l => (m.aux_sym_7014 l _ x).trans (by simp)
  obtain ⟨τ, c⟩ := exists_of_complex_lem_40 c₀ (t := (Units.mk0 _ z0)⁻¹) (by simp [aux_sym_7014])
  obtain ⟨s, Φ, B, h⟩ := aux_sym_10091 δ _ I τ ty' (eq_of_complex_lem_887 _ x) (fun l => q l ▸ mul_mem (inv_mem (r _)) (r l)) c
  obtain ⟨w, W⟩ := aux_sym_5084 T m v.V p G _ I τ c
  obtain ⟨j, f, aux_sym_5055, fd, aux_sym_1305, h⟩ := h w W
  obtain ⟨k, H, H1, H2⟩ := (aux_sym_5404 rfl).2 j f aux_sym_5055 fd
  have aux_sym_4494 : ∀ {σ}, v.AuxNs3849 σ → aux_sym_3981 v.V 1 σ := fun F a h _ => by rw [pow_one]; exact F a h
  refine ⟨_, ⟨ty, fun h a b => tr h ⟨a, b⟩, fun σ F => (F.elim (fun F => f2 σ fun a h _ => F a h) fun F => f1 σ (aux_sym_4494 F)).imp_right And.left,
    aux_sym_9054.1, aux_sym_8248, ⟨fun σ y' u F n M j a => ?_, k, H, H1, eq_of_complex_lem_887 _ x ▸ (H2 _ c.1).2 aux_sym_1305, fun y un => ?_⟩, fun σ u π F => aux_sym_1403 σ u π (aux_sym_4494 F)⟩,
    aux_sym_9054.2, (aux_sym_5404 rfl).1⟩
  · obtain ⟨u₀, n₀⟩ := (f2 σ fun a h _ => F a h).2.1
    obtain ⟨β, b, rfl, e⟩ := aux_lt_lem_509 n₀ n
    have M0 := Nat.mul_pos three_pos (lt_of_prime_coprime_lem hp a)
    obtain ⟨g, g1, g2⟩ := aux_eq_lem_1537 is b
    refine ⟨β, b, ?_, (iff_of_prime_lem_12 P i hp M0 (aux_sym_6375 n)).1 (aux_lem_31853 P i (aux_lem_11856 P i β.1 ((rc _ j (aux_sym_838.mul_left a)).2 _ ty' σ u₀ (fun a h _ => F a h) n₀))
      (aux_eq_lem_7136 β.1 _ ▸ aux_lem_16427 P i (aux_lem_4726 (e _ (Nat.mul_pos M0 (pow_pos hp.pos j))))))⟩
    rw [← eq_of_complex_lem_887 (Units.mk0 _ z0)⁻¹ x, ← o.eqv, ← eq_of_complex_lem_887 s, B.pb.2, ← aux_eq_lem_619 g2]
    exact aux_lem_12438 ((aux_sym_6690 _).2 ⟨1, by rw [one_smul]; exact c.1.smul g1⟩)
  · obtain ⟨z, rfl⟩ := o.im.1.ge un.choose_spec.1.1
    obtain ⟨t, a⟩ := (aux_sym_6690 z).1 ⟨_, un.choose_spec.1⟩
    rw [← eq_of_complex_lem_887 t z] at un ⊢
    obtain ⟨g, g1, -, g2⟩ := fr s δ Φ _ I τ w _ ty' (eq_of_complex_lem_887 _ x) (by rw [q, inv_mul_cancel₀ z0]) B W a fun g b =>
      h _ (by rw [← m.aux_mem_lem_2490 aux_sym_5055 g b, T.aux_sym_2867]; exact (H2 _ a).1 un)
    obtain ⟨γ, b, b'⟩ := (aux_iff_lem_387 is).1 g1
    exact ⟨γ, b, by rwa [map_mul, b'] at g2⟩

end aux_sym_6671.aux_sym_3000.Q
