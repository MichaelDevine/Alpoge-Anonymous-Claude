import Proofs.IntermediateField.IntermediateFieldMatrixDetLe9
import Proofs.Valuation.ValuationMvpolyPolyLe14
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly152

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.AuxNs64.P
open aux_sym_6671.aux_sym_4702 Matrix
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext
open AuxNs6498 (aux_sym_10430 Eqv AuxNs104 aux_sym_3395 aux_decl_38)
variable {Fs : ℕ → ℕ} {aux_sym_9860 : aux_sym_10109}

theorem aux_lem_21725 {D : AuxStruct54} {𝔱 : aux_sym_5898 D.n} {C : D.AuxNs171} {M : ℕ} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} (h_step_17529 : One D 𝔱) (hM : 0 < M)
    (h3 : 3 ∣ M) (hIs : Is o 1 C M m) : m.auxDef_5809 ⊤ := by
  classical
  have hns : ∀ i, ∃ (N : ℕ) (b : (m.κ →₀ ℕ) → MvPolynomial m.κ aux_sym_4014), MvPolynomial.X i ^ N -
      ∑ c ∈ m.χ, b c * MvPolynomial.monomial c 1 ∈ RingHom.ker (MvPolynomial.aeval m.z : MvPolynomial m.κ aux_sym_4014 →ₐ[aux_sym_4014] T.R) := by
    intro i
    refine mvpoly_sum_mem_of_ideal_lem _ m.χ (fun w hw h_step_16576 => ?_) i
    by_contra hw0
    obtain ⟨c, hc, h_step_19795⟩ := ne_zero_of_mvpoly_complex_lem h_step_17529 hM h3 hIs w hw0 fun P hP => hw P hP
    have := h_step_16576 c hc
    rw [MvPolynomial.aeval_monomial, map_one, one_mul] at this
    exact (Finsupp.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (h_step_19795 i hi)) this
  choose N b hb using hns
  have h_step_11608 : ∀ i, ∀ c ∈ m.χ, MvPolynomial.aeval m.z (b i c) ∈ m.A ⊤ ⊤ := by
    intro i c hc
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine sum_mem fun μ hμ => mul_mem ?_ (prod_mem fun j _ =>
      pow_mem (show m.z j ∈ m.A ⊤ ⊤ from Subring.subset_closure (Or.inr ⟨j, rfl⟩)) _)
    refine (show _ ∈ m.A ⊤ ⊤ from Subring.subset_closure (Or.inl ?_))
    refine Subring.mem_map.2 ⟨(b i c).coeff μ, ?_, rfl⟩
    exact ⟨trivial, by simp⟩
  intro i
  refine ⟨N i, fun c => if hc : c ∈ m.χ then (⟨MvPolynomial.aeval m.z (b i c), h_step_11608 i c hc⟩ : m.A ⊤ ⊤) else 0, ?_⟩
  have h1 := hb i
  rw [RingHom.mem_ker, map_sub, map_pow, MvPolynomial.aeval_X, map_sum, sub_eq_zero] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun c hc => ?_
  dsimp only
  rw [dif_pos hc, map_mul, MvPolynomial.aeval_monomial, map_one, one_mul]
  rfl
theorem aux_lem_31543 (aux_sym_8744 : aux_sym_4729.AuxStruct114 Fs) (aux_sym_1704 : aux_sym_4729.M.auxDef_11956 Fs) : aux_sym_4729.M.auxDef_2600 (aux_sym_4729.aux_sym_8270 Fs) aux_sym_9860 := fun _ _ _ _ _ T _ m aux_sym_6930 aux_sym_4713 z =>
  aux_sym_4729.M.aux_lem_18025 ((aux_sym_1704 T m aux_sym_6930 z.aux_decl_170.1).2.2 (aux_lem_21725 aux_sym_4713.1 z.aux_sym_6542.1 z.aux_sym_6542.2.1 z.is)) (aux_sym_8744.aux_sym_4537 1)

theorem aux_lem_2877 (aux_sym_8744 : aux_sym_4729.AuxStruct114 Fs) (aux_sym_6886 : auxDef_8735) (aux_sym_5630 : auxDef_13267) (ta : auxDef_10400) (sp : aux_sym_4729.M.auxDef_7853 Fs) (it : aux_sym_4729.M.auxDef_3881 Fs) (de : aux_sym_4729.M.auxDef_13972 Fs aux_sym_9860)
    (aux_sym_1427 : aux_sym_4729.M.auxDef_5151 Fs aux_sym_9860) (aux_sym_1704 : aux_sym_4729.M.auxDef_11956 Fs) (nb : aux_sym_4729.M.aux_sym_4453 Fs) : aux_sym_4729.M.aux_sym_8862 (aux_sym_4729.aux_sym_8270 Fs) aux_sym_9860 := by
  classical
  intro D 𝔱 ρ C M T o m aux_sym_6930 aux_sym_4713 z
  have ch := aux_sym_8744.aux_sym_78 z.sd.1
  obtain ⟨M0, aux_sym_7414, is, -⟩ := z.aux_sym_6542
  have on := aux_sym_4713.1
  have m0 := z.aux_decl_170.1
  obtain ⟨π, s, d, F, dl, -, sp⟩ := sp T m aux_sym_6930 z.aux_decl_170
  have d2 := aux_sym_8744.mul (Fs aux_sym_6930) (a := 2) (c := Fs aux_sym_6930)
  obtain ⟨x, x1, xs, de⟩ := de D M T o m (Fs (Fs aux_sym_6930)) z.aux_sym_9570.up 𝔱 ρ aux_sym_4713.up
  have aux_sym_9368 := xs.aux_sym_138
  obtain ⟨v, v1, ta⟩ := ta D 𝔱 ρ C M T o m on M0 aux_sym_7414 is x x1
  have al : ∀ f, T.ev x f ∈ aux_sym_4014 := fun f => mem_algebraicClosure_iff.2 (((m.aux_lem_5776 f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict aux_sym_4014 fun a => m.aux_sym_4136 (S := aux_sym_4014.toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x _ ∈ aux_sym_4014 by rw [AlgHom.commutes]; exact c.2) aux_sym_9368 a.2) (T.ev x : T.R →+* ℂ) rfl).isAlgebraic.restrictScalars ℚ)
  obtain ⟨S, hS⟩ : ∃ S : Set T.X, S = {y | ∃ g, aux_sym_4729.AuxNs4330 (Fs (Fs (Fs aux_sym_6930))) (o.mat g) ∧ Commute (o.mat g) (aux_sym_3395 ρ.ω) ∧ g • x = y} := ⟨_, rfl⟩
  have aux_sym_5953 : ∀ y ∈ S, aux_sym_4729.M.aux_sym_2741 m (Fs (Fs (Fs (Fs (Fs aux_sym_6930))))) y := fun y a => by
    obtain ⟨g, u, -, rfl⟩ := hS.le a
    exact ((aux_sym_1704 T m (Fs (Fs (Fs (Fs aux_sym_6930)))) m0.up).1 m g m0.up ((aux_sym_1427 (Fs (Fs (Fs aux_sym_6930))) T D D o 1 M m z.aux_sym_9570.up).1 D 1 M m g _ z.aux_sym_9570.up u
      (by rw [mul_one, one_mul]))).2.2.1 x xs.up
  have it' := it T m (Fs (Fs (Fs (Fs (Fs aux_sym_6930))))) m0.up (d + 2) (by omega) S aux_sym_5953 fun f a k u =>
    de (d + 2) (by omega) f a k fun g b c => u _ (hS.ge ⟨g, b, c, rfl⟩)
  obtain ⟨K1, sp⟩ := sp (Fs (Fs (Fs (Fs (Fs aux_sym_6930))))) (by omega)
  have e1 : ∀ g, aux_sym_4729.AuxNs4330 (Fs (Fs (Fs aux_sym_6930))) (o.mat g) → aux_sym_10430 D D (Fs (Fs (Fs (Fs aux_sym_6930)))).factorial (o.mat g) := fun g a =>
    aux_sym_4729.M.aux_sym_5302 aux_sym_8744 (aux_sym_4729.M.aux_lem_30134 z.sd) a ((o.inj.2 _).1 ⟨g, rfl⟩).choose_spec
  have e0 := (Fs (Fs (Fs (Fs aux_sym_6930)))).factorial_pos
  have el := aux_sym_8744.aux_sym_111 (Fs (Fs (Fs (Fs aux_sym_6930)))) (a := (Fs (Fs (Fs (Fs aux_sym_6930)))))
  generalize (Fs (Fs (Fs (Fs aux_sym_6930)))).factorial = e at e0 e1 el
  have e2 : aux_sym_10430 D D e (o.mat 1) := by
    have := aux_lem_8770 (aux_lem_11085 (one_mem (D.aux_sym_5807 M))) e0
    rwa [one_mul, show aux_sym_3395 (1 : aux_sym_5527 D.n).1 = o.mat 1 from (Matrix.map_one _ Int.cast_zero Int.cast_one).trans (map_one _).symm] at this
  have aux_sym_7858 := aux_sym_8744.pow (Fs (Fs (Fs (Fs (Fs aux_sym_6930))))) (a := e) (c := 2)
  refine ⟨e ^ 2, x, by omega, pow_pos e0 2, x1, xs.up, fun p hp n V h => ?_⟩
  obtain ⟨aux_sym_1573, co⟩ := sp p hp (by omega) V h
  have cp := (aux_sym_1704 T m aux_sym_6930 m0).2.2 (aux_lem_21725 on M0 aux_sym_7414 is) p hp (by omega) V h
  have aux_sym_7635 := it' p hp (by omega) V h
  have aux_sym_4725 := fun y a => (aux_sym_5953 y a).aux_sym_283 p hp (by omega) V h
  have pt := xs.aux_sym_283 p hp (by omega) V h
  have nb := nb D 𝔱 ρ M aux_sym_6930 z.sd aux_sym_4713 z.aux_sym_326 p hp (by omega) V h
  have G : AuxStruct77 m V p := ⟨hp, _, π, s, K1, aux_sym_1573⟩
  have h_step_34526 := fun σ => (nb σ).1 T.G o.mat m.Γ (fun g => by simpa only [one_mul, mul_one] using is.aux_sym_5807 g)
    fun γ a => (o.inj.2 _).2 ⟨1, aux_lem_11085 a⟩
  refine ⟨G, cp, pt, h_step_34526, fun hK h κ _ r δ R tor => ?_⟩
  have mem : ∀ j g, aux_sym_10430 D D e (o.mat g) → Commute (o.mat g) (aux_sym_3395 ρ.ω) → g * δ j * g⁻¹ ∈ o.mat ⁻¹' ρ.H V p M (ρ.J (j.cast o.can.2)) :=
    fun j g a b => by
      rw [Set.mem_preimage, map_mul, map_mul]
      exact (nb _).2 h e _ _ _ (Nat.coprime_of_lt_prime e0.ne' (by omega) hp).symm a (by
        rw [← map_mul, mul_inv_cancel, map_one]) b (tor j)
  have m1 := fun j => mem j 1 e2 (by simp)
  simp only [one_mul, inv_one, mul_one] at m1
  choose t l l1 aux_sym_1247 aux_sym_2187 aux_sym_3490 aux_sym_10256 using fun j => ta (δ j) (tor j).2.1
  have lv : ∀ j i, V.valuation (l j (ρ.J i)) = if i = j.cast o.can.2 then V.valuation p else 1 := fun j i => by
    have := (tor j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
      rw [ρ.wt]; simp [eq_comm]) (l1 j _)
    split_ifs at this ⊢ <;> simpa using this
  have T1 := fun j => aux_sym_5630 T m m V p κ κ r r G G R R o.can.1 cp _ (h_step_34526 _) _ (m1 j) (t j) x (by
      obtain ⟨i, z⟩ := aux_eq_lem_11235 pt
      have q := aux_sym_2165 (t j) (δ j • x) i
      rw [aux_sym_2187, ← inv_inv (δ j), ← aux_eq_lem_303] at q
      rw [eq_div_of_mul_eq (right_ne_zero_of_mul (q ▸ (aux_iff_lem_1376.1 z).1)) q.symm]
      exact div_mem (al _) (al _))
    (by simpa [lv] using congrArg V.valuation (aux_sym_1247 j)) ⟨pt, (aux_sym_2187 j).symm ▸ pt⟩
  choose Φ φ pf using fun j => (T1 j).1
  have fa : AuxStruct302 p r x t δ Φ φ := ⟨pf, ⟨pt, fun j => ⟨aux_sym_2187 j, fun i => aux_sym_10256 i _ (tor j).2.1⟩⟩, v, fun j i => l j (ρ.J (i.cast o.can.2)), v1,
    fun j i => ⟨aux_sym_3490 j _ (pf j).pb i, (lv j _).trans (if_congr (Fin.cast_inj _) rfl rfl)⟩⟩
  obtain ⟨F', -, aux_sym_5369, aux_sym_4354⟩ := co κ r R
  refine ⟨t, Φ, φ, fa, aux_sym_6886 T m m V p κ κ r r G G R R o.can.1 cp x t δ Φ φ fa d F' S aux_sym_5369 (aux_sym_4354 1) aux_sym_7635 fun y a =>
    ⟨aux_sym_4725 y a, fun i => hK _ ((aux_sym_5953 y a).aux_sym_1352 (by omega) i) ((aux_sym_4725 y a).1 i), fun j => ?_⟩⟩
  obtain ⟨g, aux_sym_6713, g1, rfl⟩ := hS.le a
  obtain ⟨γ, b, c⟩ := (T1 j).2 m.Γ le_rfl (by simp) (by simpa using hp.ne_one) _ (m1 j) _ (mem j _ (e1 g aux_sym_6713) g1)
  refine ⟨_, c, γ⁻¹, inv_mem b, ?_⟩
  simp [mul_smul, ← T.aux_sym_1126, (T.aux_sym_1126 _ _ _).trans (aux_sym_2187 j)]
end aux_sym_6671.AuxNs64.P
