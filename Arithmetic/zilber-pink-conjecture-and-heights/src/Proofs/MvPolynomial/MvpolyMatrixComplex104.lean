import Proofs.MvPolynomial.MvpolyMatrixLinearMapLe3

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxNs6027
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix MvPolynomial Complex Filter Topology
open scoped Real
variable {D : AuxStruct54} {a b r q m M R R' : ℕ} {y : V a → aux_sym_3583 D.n ℝ} {T : Fin a → aux_sym_5527 D.n} {O : Set (aux_sym_3583 D.n ℝ)} {ψ : aux_sym_3583 D.n ℝ → V r}
  {G : aux_sym_3583 D.n ℝ → aux_sym_3528 D.n q} {G' : aux_sym_3583 D.n ℝ → aux_sym_3528 q D.n} {S₀ : aux_sym_9930 q} {S₁ : aux_sym_3528 q D.n} {φ : V a → V r} {f : V a → V m} {ι : Fin r → Fin m}

theorem complex_analytic_lem_133 (c : aux_sym_298.AuxStruct68 D) (p : AuxStruct325 M y T) {z : V a} (u : z ∈ aux_sym_2849 1 a) {g : aux_sym_3583 D.n ℝ → ℂ} (h : aux_sym_2962.complexEventuallyNhdsDef_25 D g (y z)) :
    AnalyticAt ℂ (fun w => g (y w)) z := complex_lem_354 c ((aux_lem_4326.eventually_mem u).mono fun _ v => p.2.1 v) (p.2.2.1 z u) h

theorem aux_lem_15969 (c : aux_sym_298.AuxStruct68 D) (p : AuxStruct325 M y T) (e : ∀ z ∈ aux_sym_2849 1 a, y z ∈ O) (fr : aux_sym_2504 D M b O ψ G G' S₀ S₁)
    (hT : ∀ j, (aux_sym_10665.aux_sym_364 D (T j) - 1) ^ 3 = 0 ∧ aux_sym_4990 R (T j)) (d : a ≤ R ∧ D.n ≤ R ∧ q ≤ R)
    (aux_sym_8744 : ∀ z ∈ aux_sym_2849 (3 / 4) a, (∀ j, |(z j).re| ≤ 1) → aux_sym_9569 b (‖y z‖ + ‖ψ (y z)‖) ≤ R * Real.exp (R * ∑ j, ((z j).im + 1))) :
    AuxNs462 R (fun z => G (y z)) (fun z => G' (y z)) fun j => aux_sym_10665.aux_sym_364 D (T j) where
  dim := d
  aux_sym_5420 i k := ⟨fun z u => complex_analytic_lem_133 c p (aux_decl_162 u) (fr.aux_sym_5811.2 _ (e z (aux_decl_162 u)) i k).1, fun z u => complex_analytic_lem_133 c p (aux_decl_162 u) (fr.aux_sym_5811.2 _ (e z (aux_decl_162 u)) i k).2⟩
  aux_sym_3790 j := ⟨(hT j).1, fun l => ((p.2.2.2 j).2.1 l).units_val.map (Int.castRingHom ℂ).mapMatrix, fun i k =>
    (Complex.norm_intCast ((T j).1 i k)).trans_le (by exact_mod_cast ((hT j).2 i k).1)⟩
  aux_sym_5201 z u := ⟨(fr.fl _ (e z (aux_decl_162 u))).1, fun j => by
    simp only [(p.2.2.2 j).2.2 z (aux_decl_162 u)]
    exact fr.inv _ (p.2.2.2 j).1 (hT j).1 _ (e z (aux_decl_162 u))⟩
  aux_sym_8744 z u v i k := (fr.aux_sym_8744 _ (e z (aux_decl_162 u)) i k).imp (·.trans (aux_sym_8744 z u v)) (·.trans (aux_sym_8744 z u v))

theorem aux_lem_23974 (c : aux_sym_298.AuxStruct68 D) (p : AuxStruct325 M y T) (e : ∀ z ∈ aux_sym_2849 1 a, y z ∈ O) (fr : aux_sym_2504 D M b O ψ G G' S₀ S₁) (aux_sym_4826 : aux_sym_4937 R (aux_sym_6279 1000 a) f)
    (hι : ∀ z ∈ aux_sym_2849 (3 / 4) a, ∀ k, ψ (y z) k = f (aux_sym_2758 z) (ι k)) (l : 1 + R + b ≤ R') :
    aux_sym_10109 R' (fun z => Fin.append (f (aux_sym_2758 z)) (aux_sym_2758 z)) fun z => G (y z) := fun j => by
  obtain ⟨Ω, d, h⟩ := fr.aux_sym_1508
  refine ⟨fun z => ∑ t, (2 * π * I * (aux_sym_2758 z j * fderiv ℂ f (aux_sym_2758 z) (Pi.single j 1) (ι t))) • (Ω t).map (eval (ψ (y z))),
    fun i k => ?_, fun z u i k => ?_⟩
  · refine (aux_sym_360.aux_sym_39 (u := fun t z => 2 * π * I * (aux_sym_2758 z j * fderiv ℂ f (aux_sym_2758 z) (Pi.single j 1) (ι t)) * eval (ψ (y z)) (Ω t i k))
      Finset.univ fun t _ => ?_).congr fun z _ => Matrix.sum_apply ..
    exact ((((aux_sym_360.aux_lem_528 (g := (aux_sym_2758 · j)) ⟨Fin.natAdd m j, fun z _ => (Fin.append_right (f (aux_sym_2758 z)) (aux_sym_2758 z) j).symm⟩).mul
      (((aux_sym_4826.2 (ι t) j).pull aux_lem_1643).ext fun i => ⟨Fin.castAdd a i, fun z _ => (Fin.append_left (f (aux_sym_2758 z)) (aux_sym_2758 z) i).symm⟩)).aux_sym_828 _).mul
      (aux_sym_360.aux_sym_1783 (u := fun z => ψ (y z)) (d t i k) fun s => aux_sym_360.aux_lem_528 ⟨Fin.castAdd a (ι s), fun z u =>
        (hι z u s).trans (Fin.append_left (f (aux_sym_2758 z)) (aux_sym_2758 z) _).symm⟩)).mono (by omega)
  · have n : AnalyticAt ℂ (fun w : ℂ => z + w • (Pi.single j 1 : V a)) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have z0 : z + (0 : ℂ) • (Pi.single j 1 : V a) = z := by simp
    have ev : ∀ᶠ w : ℂ in 𝓝 0, z + w • (Pi.single j 1 : V a) ∈ aux_sym_2849 (3 / 4) a :=
      n.continuousAt.eventually (aux_lem_4326.eventually_mem (Set.mem_of_eq_of_mem z0 u))
    have aux_sym_5336 := h (fun w => y (z + w • Pi.single j 1)) (ev.mono fun w v => e _ (aux_decl_162 v)) ((p.2.2.1 z (aux_decl_162 u)).comp_of_eq n z0) i k
    have dl : ∀ t, deriv (fun w : ℂ => ψ (y (z + w • Pi.single j 1)) t) 0 =
        2 * π * I * (aux_sym_2758 z j * fderiv ℂ f (aux_sym_2758 z) (Pi.single j 1) (ι t)) := fun t => by
      have H : HasDerivAt (fun w : ℂ => f (aux_sym_2758 (z + w • Pi.single j 1))) (fderiv ℂ f (aux_sym_2758 z) (aux_decl_190 z (Pi.single j 1))) 0 :=
        ((aux_sym_4826.1 _ (aux_lem_1643 u)).differentiableAt.hasFDerivAt.comp z (deriv_lem_8 z)).hasLineDerivAt _
      refine (EventuallyEq.deriv_eq (ev.mono fun w v => hι _ v t)).trans ((hasDerivAt_pi.1 H (ι t)).deriv.trans ?_)
      rw [aux_eq_lem_7407, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    simp only [dl, z0] at aux_sym_5336
    exact (HasDerivAt.deriv ((complex_analytic_lem_133 c p (aux_decl_162 u) (fr.aux_sym_5811.2 _ (e z (aux_decl_162 u)) i k).1).differentiableAt.hasFDerivAt.hasLineDerivAt _)).symm.trans aux_sym_5336

section
variable (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_10449 : auxDef_2474) (aux_sym_4565 : auxDef_13956) (un : auxDef_6783) (no : auxDef_10920) (aux_sym_6407 : auxDef_13518) (aux_sym_6077 : detDef) (cn : eventuallyDef_6)
  {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (bs : D.Base M θ 𝒯)
  {s : ℕ} {ζ : V s} {F : ℕ → ℕ} (o : AuxNs4220 ζ F) (g : AuxStruct92 D b) (l : b ≤ R) (ac : aux_sym_8442 D M θ ζ b O ψ) (fr : aux_sym_2504 D M b O ψ G G' S₀ S₁)
include o in
theorem aux_lem_28344 {j k : ℕ} (h : j ≤ k) (x : ℕ) : F^[j] x ≤ F^[k] x :=
  Function.monotone_iterate_of_id_le (fun x => (AuxNs4961.aux_sym_151 le_rfl).trans (o.aux_sym_8744.le x)) h x
include aux_sym_1771 aux_sym_10449 aux_sym_4565 un no aux_sym_6407 aux_sym_6077 cn M0 aux_sym_7414 bs o g l ac fr

theorem aux_decl_164 (c : AuxNs204 ζ R 1000 φ) (mp : Set.MapsTo φ (aux_sym_6279 1000 a) (ψ '' O)) :
    ∃ 𝔉, aux_sym_4729.F.complexDistFinsetDef_2 D θ 𝔉 (fun δ e => aux_sym_8248 (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ AuxStruct101 a, ∃ w ∈ O, 𝔉 w ∧ aux_sym_10910 (A 8 (F^[2] R)) w ∧ ψ w = φ x := by
  obtain ⟨K, -⟩ := aux_sym_1771 D
  have aux_sym_5420 := c.1.aux_sym_5420
  have aux_sym_5368 : aux_sym_6058 R := le_trans g.aux_sym_10448.1 l
  have gp : ∀ k, ∀ x ∈ aux_sym_6279 900 a, ‖φ x k‖ * ∏ j, ‖x j‖ ^ R ≤ (F^[2] R : ℕ) := fun k =>
    aux_sym_10449 s ζ F R o aux_sym_5368 a c.1.1 (φ · k) (fun x u => analyticAt_pi_iff.1 (aux_sym_5420 x u) k) (c.1.aux_sym_4870 k)
  have aux_sym_1501 : R ≤ F^[2] R := aux_lem_28344 o (j := 0) zero_le_two R
  generalize F^[2] R = S at gp aux_sym_1501
  obtain ⟨⟨aux_sym_6895, -, m, aux_sym_6506, f, aux_sym_4826, aux_sym_4870, hk⟩, im⟩ := c
  choose ι hι using hk
  have B : aux_sym_6058 S := le_trans aux_sym_5368 aux_sym_1501
  have aux_sym_9270 := l.trans aux_sym_1501
  have aux_sym_3125 := g.aux_sym_10448.2.1.trans aux_sym_9270
  have aux_sym_9003 : (1 : V a) ∈ AuxStruct101 a := fun j => ⟨one_ne_zero, norm_one.le⟩
  obtain ⟨y₀, u₀, e₀⟩ := mp (aux_subset_lem_218 (by norm_num) aux_sym_9003)
  obtain ⟨γ, hγ, h_step_24289⟩ := ac.aux_sym_3679 y₀ u₀
  obtain ⟨y, T, p, aux_sym_3129, e⟩ := aux_sym_4565 D M κ θ 𝒯 M0 aux_sym_7414 bs s ζ b r O ψ a φ ac aux_sym_5420 mp _ (ac.inv γ hγ y₀ u₀).1 ((ac.inv γ hγ y₀ u₀).2.trans e₀)
  have n0 : ‖y 0‖ ≤ A 3 S := by
    have n1 : ‖ψ y₀‖ ≤ S := e₀ ▸ (pi_norm_le_iff_of_nonneg S.cast_nonneg).2 fun k => by simpa using gp k 1 (aux_subset_lem_218 (by norm_num) aux_sym_9003)
    have := exp_le_lem_224 (b := b) (B := S) (C := A 3 S) (norm_nonneg (ψ y₀)) le_rfl le_rfl (le_trans (by decide) B) (by simpa using n1) (by simp)
      (AuxNs4961.aux_sym_9569 B (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_151 aux_sym_9270) (AuxNs4961.aux_sym_255 B (j := 0) (AuxNs4961.aux_sym_2745 B (by decide)) le_rfl)) (AuxNs4961.aux_sym_151 aux_sym_9270)) (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_151 aux_sym_9270) (AuxNs4961.aux_sym_151 le_rfl))
    rw [add_zero, mul_zero, Real.exp_zero, mul_one] at this
    exact aux_sym_3129 ▸ h_step_24289.trans this
  obtain ⟨N, aux_sym_1545, hT, gy⟩ := un D M (A 3 S) a y T (aux_lem_28044 g (AuxNs4961.aux_sym_151 aux_sym_9270)) (AuxNs4961.aux_sym_151 (aux_sym_6895.trans aux_sym_1501)) p n0
  rw [AuxNs4961.aux_eq_lem_6854] at aux_sym_1545 hT gy
  have hψ : ∀ z ∈ aux_sym_2849 (3 / 4) a, ∀ k, ψ (y z) k = f (aux_sym_2758 z) (ι k) := fun z u k => (congrFun (e z (aux_decl_162 u)).2 k).trans (hι k _ (aux_lem_1643 u))
  have aux_sym_5355 : AuxNs462 (A 9 S) (fun z => G (y z)) (fun z => G' (y z)) fun j => aux_sym_10665.aux_sym_364 D (T j) :=
    aux_lem_15969 K p (fun z u => (e z u).1) fr (fun j => ⟨(hT j).1 ▸ aux_eq_zero_lem_259 (aux_sym_1545.2.2 j j j).2, aux_lem_14130 (hT j).2 (AuxNs4961.aux_le_lem_8047 (by decide))⟩)
      ⟨AuxNs4961.aux_sym_151 (aux_sym_6895.trans aux_sym_1501), AuxNs4961.aux_sym_151 aux_sym_3125, AuxNs4961.aux_sym_151 (fr.aux_sym_5811.1.trans aux_sym_9270)⟩ fun z u v =>
      exp_le_lem_224 (B := A 6 S) (norm_nonneg _) (norm_nonneg _) (Finset.sum_nonneg fun j _ => aux_le_lem_8296 u j) (AuxNs4961.aux_sym_2745 B (by decide))
        ((gy z u).trans (norm_exp_le_lem u v (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_le_lem_8047 (by decide)) (AuxNs4961.aux_sym_9569 B (AuxNs4961.aux_sym_2745 B (by decide)) le_rfl)) (AuxNs4961.aux_le_lem_8047 (by decide))))
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (e z (aux_decl_162 u)).2 ▸
          aux_lem_20000 u (gp k _ (aux_mem_lem_2597 u)) (AuxNs4961.aux_sym_151 le_rfl) (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_2745 B (by decide)) (AuxNs4961.aux_sym_151 aux_sym_1501)))
        (AuxNs4961.aux_sym_9569 B (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_151 aux_sym_9270) (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_2745 B (by decide)) le_rfl)) (AuxNs4961.aux_sym_151 aux_sym_9270)) (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_151 aux_sym_9270) (AuxNs4961.aux_le_lem_8047 (by decide)))
  have fl : ∀ z ∈ aux_sym_2849 (3 / 4) a, aux_sym_6424 D S₀ S₁ (y z) (G (y z)) := fun z u => (fr.fl _ (e z (aux_decl_162 u)).1).2
  obtain ⟨aux_sym_6886, ho⟩ := no D M _ _ a q y T N _ _ S₀ S₁ (aux_lem_28044 g (AuxNs4961.aux_sym_151 aux_sym_9270)) p (n0.trans (Nat.cast_le.2 (AuxNs4961.aux_le_lem_8047 (by decide)))) aux_sym_1545
    (fun j => (hT j).1) aux_sym_5355 fl
  obtain ⟨Γ, h_step_34631, hΓ⟩ := fr.aux_sym_7426
  have cl := aux_sym_6077 s ζ (A 9 S) a D.n q m f _ _ _ (aux_sym_9261 D.L ℂ) (AuxNs4961.aux_sym_7269 B) (AuxNs4961.aux_sym_151 (aux_sym_6506.trans aux_sym_1501)) (aux_sym_4826.mono (AuxNs4961.aux_sym_151 aux_sym_1501) subset_rfl)
    (fun i => (aux_sym_4870 i).mono (AuxNs4961.aux_sym_151 aux_sym_1501) subset_rfl fun _ _ => rfl) aux_sym_5355
    (aux_lem_23974 K p (fun z u => (e z u).1) fr aux_sym_4826 hψ (AuxNs4961.ad B (AuxNs4961.ad B (AuxNs4961.aux_sym_2745 B (by decide)) (AuxNs4961.aux_sym_151 aux_sym_1501)) (AuxNs4961.aux_sym_151 aux_sym_9270))) (aux_sym_6671.L.det_ne_zero_lem_7 D.mem)
    fun i k => ((aux_sym_360.aux_sym_1783 (u := fun z => ψ (y z)) (h_step_34631 i k) fun t => aux_sym_360.aux_lem_528 ⟨ι t, fun z u => hψ z u t⟩).mono
      ((mul_one b).trans_le (AuxNs4961.aux_sym_151 aux_sym_9270))).congr fun z u => congrFun₂ (hΓ _ (e z (aux_decl_162 u)).1) i k
  rw [AuxNs4961.aux_eq_lem_6854] at cl ho
  obtain ⟨ι₀, h₀⟩ := ac.aux_sym_5344
  refine ⟨_, cn D κ θ M _ a m q y T (fun z => f (aux_sym_2758 z)) (fun i => ι (ι₀ i)) _ S₀ S₁ (AuxNs4961.aux_sym_7269 B) (AuxNs4961.aux_sym_151 aux_sym_3125) p
    (fun z u => (aux_sym_4826.1 _ (aux_lem_1643 (aux_sym_3409 u))).comp (complex_analytic_lem_114 z)) (fun i k => (aux_sym_5355.aux_sym_5420 i k).1.mono aux_sym_3409) (fun z u => ⟨?_, fl z (aux_sym_3409 u), ?_⟩) cl,
    fun x u => ?_⟩
  · exact (h₀ _ (e z (aux_decl_162 (aux_sym_3409 u))).1).imp fun c w => ⟨w.1, fun i => (w.2 i).trans (congrArg (c * ·) (hψ z (aux_sym_3409 u) _))⟩
  · refine ((aux_lem_19921 (aux_sym_5420 _ (aux_lem_1643 (aux_sym_3409 u))).differentiableAt (im _ (aux_lem_1643 (aux_sym_3409 u))) (φ (aux_sym_2758 z))).and
      (nhdsWithin_le_nhds (aux_lem_4326.mem_nhds (aux_decl_162 (aux_sym_3409 u))))).mono fun w v h => v.1 ?_
    rw [← (e w v.2).2, h, (e z (aux_decl_162 (aux_sym_3409 u))).2]
  · obtain ⟨z, hz, rfl⟩ := aux_le_lem_3914 u
    have aux_sym_10669 : z ∈ aux_sym_8115 a := fun j => ⟨(hz j).1, lt_of_lt_of_le (by norm_num) (hz j).2⟩
    obtain ⟨x, hx, aux_sym_8270, tr⟩ := ho z fun j => ⟨(hz j).1.le, (hz j).2⟩
    have := aux_sym_6407 D _ a N (aux_lem_28044 g (AuxNs4961.aux_sym_151 aux_sym_9270)) (aux_lem_16562 aux_sym_1545 (AuxNs4961.aux_le_lem_8047 (by decide))) aux_sym_6886 (fun j => (z j).im) (fun j => (hz j).2) x hx aux_sym_8270 _ tr
    rw [AuxNs4961.aux_eq_lem_6854] at this
    exact ⟨y z, (e z (aux_decl_162 (aux_sym_3409 aux_sym_10669))).1, ⟨z, aux_sym_10669, rfl⟩, this, (e z (aux_decl_162 (aux_sym_3409 aux_sym_10669))).2⟩

theorem aux_sym_7565 (aux_sym_3836 : AuxNs2555 ζ R (Set.univ : Set (V r)) (auxDef_5809 ζ b)) :
    ∃ 𝔉, aux_sym_4729.F.complexDistFinsetDef_2 D θ 𝔉 (fun δ e => R * aux_sym_8248 (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ O, ∃ γ ∈ D.aux_sym_5807 M, 𝔉 (aux_sym_47 γ x) ∧ aux_sym_10910 (A 8 (F^[2] R)) (aux_sym_47 γ x) := by
  obtain ⟨N, hN, a, φ, c, aux_sym_3836⟩ := aux_sym_3836
  have : ∀ i, ∃ 𝔉, aux_sym_4729.F.complexDistFinsetDef_2 D θ 𝔉 (fun δ e => aux_sym_8248 (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ AuxStruct101 (a i), φ i x ∈ ψ '' O → ∃ w ∈ O, 𝔉 w ∧ aux_sym_10910 (A 8 (F^[2] R)) w ∧ ψ w = φ i x := fun i => by
    by_cases h : ∃ x ∈ AuxStruct101 (a i), φ i x ∈ ψ '' O
    · obtain ⟨x, u, w, v, e⟩ := h
      have u' : x ∈ aux_sym_6279 1000 (a i) := aux_subset_lem_218 (by norm_num) u
      exact (aux_decl_164 aux_sym_1771 aux_sym_10449 aux_sym_4565 un no aux_sym_6407 aux_sym_6077 cn M0 aux_sym_7414 bs o g l ac fr (c i).1 fun x' u'' => ac.im w v _ fun Q z => e ▸ ((c i).2 Q z).elim
        (fun k => iff_of_true (k x u') (k x' u'')) fun k => iff_of_false (k x u') (k x' u'')).imp fun _ k => ⟨k.1, fun x u _ => k.2 x u⟩
    · exact ⟨_, aux_lem_2729, fun x u v => (h ⟨x, u, v⟩).elim⟩
  choose 𝔉 h h' using this
  refine ⟨_, exists_of_card_lem_6 h ((Fintype.card_fin N).trans_le hN), fun x u => ?_⟩
  obtain ⟨i, z, v, e⟩ := aux_sym_3836 (ψ x) trivial
  obtain ⟨w, u', k, k', e'⟩ := h' i z v ⟨x, u, e.symm⟩
  obtain ⟨ι, t⟩ := ac.aux_sym_5344
  obtain ⟨c, c0, d⟩ := t x u
  obtain ⟨c', h_step_5013, d'⟩ := t w u'
  obtain ⟨γ, hγ, rfl⟩ := (bs.sep x (ac.op.2 x u).1 w (ac.op.2 w u').1).1 ⟨c' / c, div_ne_zero h_step_5013 c0, funext fun j => by
    rw [Pi.smul_apply, d, d', e', e, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ c0]⟩
  exact ⟨γ, hγ, ⟨i, k⟩, k'⟩
end

theorem top (aux_sym_1771 : aux_sym_298.auxDef_11976) (ce : auxDef_8050) (aux_sym_10449 : auxDef_2474) (aux_sym_4565 : auxDef_13956) (un : auxDef_6783) (no : auxDef_10920) (aux_sym_6407 : auxDef_13518) (aux_sym_6077 : detDef) (cn : eventuallyDef_6) (aux_sym_3555 : auxDef_13361) : auxDef_6280 := by
  intro D M κ _ θ 𝒯 M0 aux_sym_7414 bs s ζ F b o g ⟨𝒪, n, aux_sym_3836, h⟩ P sp
  have B := g.aux_sym_10448.1
  have l : b ≤ F^[115 * b] b := aux_lem_28344 o (j := 0) (Nat.zero_le _) b
  have L : A 12 (F^[2] (F^[115 * b] b)) ≤ aux_sym_17 (aux_sym_8270 F) b := by
    have aux_sym_6691 : b + b ≤ aux_sym_8270 F b := ((AuxNs4961.ad B (AuxNs4961.aux_sym_151 le_rfl) (AuxNs4961.aux_sym_151 le_rfl)).trans (o.aux_sym_8744.le b)).trans (aux_lem_28344 o (j := 1) (k := 99) (by decide) b)
    have aux_sym_8407 : 1 ≤ b := le_trans (by decide) B
    have a2 : ∀ x, A 12 x ≤ F^[2] x := fun x =>
      (AuxNs4961.aux_le_lem_8047 (k := 9 + 9) (by decide)).trans (AuxNs4961.aux_eq_lem_6854.ge.trans ((o.aux_sym_8744.le _).trans (o.aux_sym_8744.mono (o.aux_sym_8744.le x))))
    refine (a2 _).trans ?_
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, aux_sym_17]
    generalize aux_sym_8270 F b = t at aux_sym_6691
    rw [aux_sym_8270, ← Function.iterate_mul]
    exact aux_lem_28344 o (by omega) b
  have cl : ∀ r ≤ b, AuxNs2555 ζ (F^[115 * b] b) (Set.univ : Set (V r)) (auxDef_5809 ζ b) := fun r k =>
    (ce s ζ F b r o B k).mono (aux_lem_28344 o (Nat.mul_le_mul_left _ k) b) subset_rfl
  generalize F^[115 * b] b = R at l L cl
  have : ∀ O : 𝒪, ∃ 𝔉, aux_sym_4729.F.complexDistFinsetDef_2 D θ 𝔉 (fun δ e => R * aux_sym_8248 (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ O.1, ∃ γ ∈ D.aux_sym_5807 M, 𝔉 (aux_sym_47 γ x) ∧ aux_sym_10910 (A 8 (F^[2] R)) (aux_sym_47 γ x) := fun O =>
    let ⟨r, _, _, _, _, _, _, ac, fr⟩ := h O.1 O.2
    aux_sym_7565 aux_sym_1771 aux_sym_10449 aux_sym_4565 un no aux_sym_6407 aux_sym_6077 cn M0 aux_sym_7414 bs o g l ac fr (cl r ac.op.1)
  choose 𝔉 k k' using this
  have aux_sym_1501 : R ≤ F^[2] R := aux_lem_28344 o (j := 0) zero_le_two R
  generalize F^[2] R = S at L k k' aux_sym_1501
  have aux_sym_9270 : b ≤ A 8 S := AuxNs4961.aux_sym_151 (l.trans aux_sym_1501)
  refine aux_lem_16931 (aux_sym_3555 D M κ θ 𝒯 M0 aux_sym_7414 bs (A 8 S) _ _ P (le_trans B aux_sym_9270) (g.aux_sym_10448.2.1.trans aux_sym_9270) (aux_lem_14130 sp aux_sym_9270) (fun x u => ?_)
    (exists_of_card_lem_6 k ((Fintype.card_coe 𝒪).trans_le n))) (fun x u => aux_lem_12521 u (one_div_le_one_div_of_le
      (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) B)) (Nat.cast_le.2 aux_sym_9270))) fun δ e => ?_
  · obtain ⟨O, v, w⟩ := aux_sym_3836 x u
    obtain ⟨γ, hγ, p, p'⟩ := k' ⟨O, v⟩ x w
    exact ⟨γ, hγ, ⟨_, p⟩, p'⟩
  · have t : ∀ x j, x ≤ A 12 S → x ≤ aux_sym_8248 j (δ + e + aux_sym_17 (aux_sym_8270 F) b) := fun x j p =>
      ((p.trans L).trans le_add_self).trans (aux_le_lem_7277 (j := 0) j.zero_le)
    exact (aux_lem_8076 (t _ _ (AuxNs4961.aux_eq_lem_6854.le.trans (AuxNs4961.aux_le_lem_8047 (by decide)))) (aux_lem_8076 (t _ _ (AuxNs4961.aux_sym_151 (l.trans aux_sym_1501))) (aux_lem_8076 (t _ _ (AuxNs4961.aux_sym_151 aux_sym_1501))
      (aux_le_lem_6580 _ (Nat.add_le_add_left L _))))).trans (aux_le_lem_7277 (by omega))

end aux_sym_4729.AuxNs475.AuxNs6027
