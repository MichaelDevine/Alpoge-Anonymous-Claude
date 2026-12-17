import Proofs.Padic.PadicMatrixSubalgebraLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs3605.X
open Matrix Filter Topology
theorem aux_decl_130 {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [NormOneClass A] {κ : Type} [Fintype κ]
    [DecidableEq κ] {B : Matrix κ κ A} {r : ℝ} (aux_sym_6612 : 0 ≤ r) (r1 : r < 1) (h : AuxStruct196 r (B - 1)) : ∃ B', B * B' = 1 ∧ AuxStruct196 1 B' := by
  have h' : AuxStruct196 r (1 - B) := by simpa using aux_sym_191 h
  have aux_sym_9569 : ∀ n : ℕ, AuxStruct196 (1 * r ^ n) ((1 - B) ^ n) := fun n => by
    induction n with
    | zero => simpa using aux_sym_62
    | succ n ih => rw [pow_succ, pow_succ, ← mul_assoc]; exact mul (by positivity) aux_sym_6612 ih h'
  obtain ⟨L, t⟩ := aux_decl_25 (fun n => ∑ i ∈ Finset.range n, (1 - B) ^ i) r1 fun n => by
    rw [Finset.sum_range_succ, add_sub_cancel_left]; exact aux_sym_9569 n
  refine ⟨L, (sub_eq_zero.1 (aux_sym_11028 fun ε e => mono (of_matrix_tendsto_lem ((t.const_mul B).const_sub 1) (aux_sym_3431 (C := 1) aux_sym_6612 r1)
    (.of_forall fun n => ?_)) e.le)).symm, of_matrix_tendsto_lem t tendsto_const_nhds (.of_forall fun n => aux_sym_39 _ _ zero_le_one fun i _ =>
      mono (aux_sym_9569 i) (by simpa using pow_le_one₀ aux_sym_6612 r1.le))⟩
  have := mul_neg_geom_sum (1 - B) n
  rw [sub_sub_cancel] at this
  rw [this, sub_sub_cancel]; exact aux_sym_9569 n
theorem aux_sym_8502 : auxDef_10478 := by
  intro h_step_13078 HH HD aux_sym_3383 p _ S ζ A c T N hN
  obtain ⟨N', hN', l', t⟩ := h_step_13078 p S ζ A c T N hN
  obtain ⟨γ, hγ, c1, z0, aux_sym_10448⟩ := deep T hN' (ε := 1 / 2) (by norm_num)
  have h_step_8605 := l' hγ
  have nN := (T.aux_sym_9307 N hN).1
  have aux_sym_4629 : ∀ g, ∀ h ∈ N ⊓ S.χ.ker, g⁻¹ * h * g ∈ N ⊓ S.χ.ker := fun g h hh => by
    simpa using (inferInstance : (N ⊓ S.χ.ker).Normal).conj_mem h hh g⁻¹
  have q0 := aux_lt_lem_13 (p := p)
  have aux_sym_1323 := aux_lt_lem_1132 (p := p)
  have p0 : (0 : ℝ) < p := inv_pos.1 q0
  have ql : ∀ n : ℕ, (p : ℝ)⁻¹ ^ (n + 1) < 1 := fun n => pow_lt_one₀ q0.le aux_sym_1323 n.succ_ne_zero
  let F : Subring S.Λ :=
    { carrier := {x | S.aux_sym_4831 (N ⊓ S.χ.ker) x}
      mul_mem' := fun a b g hg => by rw [map_mul, a g hg, b g hg]
      one_mem' := fun g _ => map_one _
      add_mem' := fun a b g hg => by rw [map_add, a g hg, b g hg]
      zero_mem' := fun g _ => map_zero _
      neg_mem' := fun a g hg => by rw [map_neg, a g hg] }
  have cl : IsClosed (F : Set S.Λ) := by
    have : (F : Set S.Λ) = ⋂ g ∈ N ⊓ S.χ.ker, {x | S.a g x = x} := by ext x; simp only [Set.mem_iInter]; rfl
    rw [this]
    exact isClosed_biInter fun g _ => isClosed_eq (AddMonoidHomClass.isometry_of_norm (S.a g) (T.iso g)).continuous continuous_id
  have : CompleteSpace F := cl.completeSpace_coe
  have st : ∀ x ∈ F, (S.a γ : S.Λ →+* S.Λ) x ∈ F := fun x hx g hg => by
    show S.a g (S.a γ x) = S.a γ x
    conv_rhs => rw [← hx _ (aux_sym_4629 γ g hg)]
    rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, ← map_mul]; congr 2; group
  refine ⟨‖S.z γ‖⁻¹, fun κ _ _ ρ hc hm hr => ?_⟩
  have aux_sym_755 : (p : ℝ)⁻¹ ^ 19 * ((p : ℝ) ^ 5) ^ 3 = (p : ℝ)⁻¹ ^ 4 := by
    rw [show (p : ℝ)⁻¹ ^ 19 * ((p : ℝ) ^ 5) ^ 3 = (p : ℝ)⁻¹ ^ 4 * ((p : ℝ)⁻¹ * p) ^ 15 by ring, inv_mul_cancel₀ p0.ne', one_pow, mul_one]
  have h_step_45266 : (p : ℝ)⁻¹ ^ 20 * p = (p : ℝ)⁻¹ ^ 19 := by field_simp
  obtain ⟨B₁, aux_sym_8407, aux_sym_6691⟩ := HH p S ζ A c T κ ρ hc N hN _ hm (by positivity) (h_step_45266 ▸ ql 18) hr
  rw [h_step_45266] at aux_sym_8407
  have aux_sym_7843 : ∀ (B : Matrix κ κ S.Λ), ∀ g ∈ N, ∀ g' ∈ N, S.up (ρ (g * g')) * B.map (S.a (g * g')) =
      S.up (ρ g) * (S.up (ρ g') * B.map (S.a g')).map (S.a g) := fun B g hg g' hg' => by
    simp only [aux_lem_16729, aux_eq_lem_6579, eq_of_matrix_lem_932, hm.2 g hg g' hg', aux_sym_4102, Matrix.mul_assoc]
  have aux_sym_10648 : ∀ (B B' : Matrix κ κ S.Λ) (g : S.G) (ε : ℝ), 0 ≤ ε → B * B' = 1 → AuxStruct196 1 B → AuxStruct196 1 B' → AuxStruct196 ε (ρ g - 1) →
      AuxStruct196 ε (B.map (S.a g) - B) → AuxStruct196 ε (B' * (S.up (ρ g) * B.map (S.a g)) - 1) := fun B B' g ε e a x y u v => by
    have := of_matrix_lem_33 e y (add (of_matrix_lem_181 e (aux_lem_19000 S u) (of_matrix_lem_331 T g x)) v)
    rwa [aux_sym_6309, aux_eq_lem_56, Matrix.sub_mul, Matrix.one_mul, sub_add_sub_cancel, Matrix.mul_sub, mul_eq_one_comm.1 a] at this
  obtain ⟨B₁', aux_sym_7635, aux_sym_4725⟩ := aux_decl_130 (by positivity) (ql 18) aux_sym_8407
  have aux_sym_6147 : ∀ i j, (B₁' * (S.up (ρ γ) * B₁.map (S.a γ))) i j ∈ F := fun i j g hg => by
    have a : B₁'.map (S.a g) = B₁' * S.up (ρ g) := by
      calc _ = B₁' * (S.up (ρ g) * B₁.map (S.a g)) * B₁'.map (S.a g) := by rw [aux_sym_6691 g hg, mul_eq_one_comm.1 aux_sym_7635, Matrix.one_mul]
        _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← aux_lem_16729, aux_sym_7635, matrix_eq_lem_238, Matrix.mul_one]
    have : (B₁' * (S.up (ρ γ) * B₁.map (S.a γ))).map (S.a g) = B₁' * (S.up (ρ γ) * B₁.map (S.a γ)) := by
      rw [aux_lem_16729, a, Matrix.mul_assoc, ← aux_sym_7843 B₁ g hg.1 γ h_step_8605, show g * γ = γ * (γ⁻¹ * g * γ) by group,
        aux_sym_7843 B₁ γ h_step_8605 _ (aux_sym_4629 γ g hg).1, aux_sym_6691 _ (aux_sym_4629 γ g hg)]
    exact congrFun (congrFun this i) j
  have aux_sym_6170 : AuxStruct196 ((p : ℝ)⁻¹ ^ 19) (B₁' * (S.up (ρ γ) * B₁.map (S.a γ)) - 1) :=
    aux_sym_10648 _ _ _ _ (by positivity) aux_sym_7635 (aux_sym_3679 (ql 18).le aux_sym_8407) aux_sym_4725 (mono (hr γ h_step_8605) (pow_le_pow_of_le_one q0.le aux_sym_1323.le (by norm_num))) (by
      have := aux_sym_60 (of_matrix_lem_331 T γ aux_sym_8407) aux_sym_8407
      rwa [aux_lem_15436, matrix_eq_lem_238, sub_sub_sub_cancel_right] at this)
  have m1 : ∀ X : Matrix κ κ F, (X - 1).map F.subtype = X.map F.subtype - 1 := fun X => by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨B₂, U', d1, d2, d3, aux_sym_5663⟩ := HD F ((S.a γ : S.Λ →+* S.Λ).restrict F F st) (p ^ 5) ((p : ℝ)⁻¹ ^ 19)
    (one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).pos)) (by positivity)
    (lt_of_eq_of_lt aux_sym_755 (ql 3)) (fun x => T.iso γ x) (fun x => by
      obtain ⟨x₀, y, a, b, d, e, f⟩ := (t γ hγ c1 x x.2).1
      refine ⟨⟨x₀, ?_⟩, ⟨y, a⟩, Subtype.ext b, Subtype.ext d, e, f⟩
      rw [eq_sub_of_add_eq d.symm]; exact F.sub_mem x.2 (F.sub_mem (st y a) a))
    κ (Matrix.of fun i j => ⟨_, aux_sym_6147 i j⟩) fun i j => by
      have := congrFun (congrFun (m1 (Matrix.of fun i j => ⟨_, aux_sym_6147 i j⟩)) i) j
      exact le_of_eq_of_le (congrArg (fun x : S.Λ => ‖x‖) this) (aux_sym_6170 i j)
  rw [show (p : ℝ)⁻¹ ^ 19 * p ^ 5 = (p : ℝ)⁻¹ ^ 14 by field_simp] at d1 d2
  have h_step_15848 : AuxStruct196 ((p : ℝ)⁻¹ ^ 14) (B₂.map F.subtype - 1) := m1 B₂ ▸ d1
  have h_step_21240 : AuxStruct196 ((p : ℝ)⁻¹ ^ 14) (U'.map F.subtype - 1) := m1 U' ▸ d2
  have h_step_52522 : B₁' * (S.up (ρ γ) * B₁.map (S.a γ)) * (B₂.map F.subtype).map (S.a γ) = B₂.map F.subtype * U'.map F.subtype := by
    have := congrArg (fun X => X.map F.subtype) aux_sym_5663
    simp only [Matrix.map_mul] at this
    exact this
  have fU : ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → (U'.map F.subtype).map (S.a g) = U'.map F.subtype := fun g hg l => by
    ext i j; exact (t γ hγ c1 _ (U' i j).2).2.2 (congrArg Subtype.val (congrFun (congrFun d3 i) j)) g hg l
  have aux_sym_10569 : ∀ g ∈ N ⊓ S.χ.ker, (B₂.map F.subtype).map (S.a g) = B₂.map F.subtype := fun g hg => by ext i j; exact (B₂ i j).2 g hg
  generalize B₂.map F.subtype = D at *
  generalize U'.map F.subtype = U at *
  obtain ⟨D', aux_sym_7167, aux_sym_4350⟩ := aux_decl_130 (by positivity) (ql 13) h_step_15848
  have aux_sym_6050 : AuxStruct196 1 (B₁ * D) := of_matrix_lem_33 zero_le_one (aux_sym_3679 (ql 18).le aux_sym_8407) (aux_sym_3679 (ql 13).le h_step_15848)
  have h_step_21784 : AuxStruct196 1 (D' * B₁') := of_matrix_lem_33 zero_le_one aux_sym_4350 aux_sym_4725
  have aux_sym_6562 : B₁ * D * (D' * B₁') = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, aux_sym_7167, Matrix.one_mul, aux_sym_7635]
  have aux_sym_3055 : ∀ g ∈ N ⊓ S.χ.ker, S.up (ρ g) * (B₁ * D).map (S.a g) = B₁ * D := fun g hg => by
    rw [aux_lem_16729, aux_sym_10569 g hg, ← Matrix.mul_assoc, aux_sym_6691 g hg]
  have aux_sym_2416 : S.up (ρ γ) * (B₁ * D).map (S.a γ) = B₁ * D * U := by
    rw [Matrix.mul_assoc B₁, ← h_step_52522, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_7635, Matrix.one_mul, aux_lem_16729, Matrix.mul_assoc]
  generalize B₁ * D = B at *
  generalize D' * B₁' = B' at *
  have iB' := mul_eq_one_comm.1 aux_sym_6562
  have aux_sym_6313 : ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → ∀ k : ℕ, (U ^ k).map (S.a g) = U ^ k := fun g hg l k => by
    induction k with
    | zero => rw [pow_zero, matrix_eq_lem_238]
    | succ k ih => rw [pow_succ, aux_lem_16729, ih, fU g hg l]
  have aux_sym_9490 : ∀ k : ℕ, S.up (ρ (γ ^ k)) * B.map (S.a (γ ^ k)) = B * U ^ k ∧ AuxStruct196 1 (U ^ k) := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, hm.1, aux_eq_lem_56, aux_lem_10833, Matrix.one_mul, Matrix.mul_one]; exact ⟨rfl, aux_sym_62⟩
    | succ k ih =>
      rw [pow_succ', aux_sym_7843 B γ h_step_8605 _ (N.pow_mem h_step_8605 k), ih.1, aux_lem_16729, aux_sym_6313 γ h_step_8605 le_rfl, ← Matrix.mul_assoc, aux_sym_2416, pow_succ', Matrix.mul_assoc]
      exact ⟨rfl, of_matrix_lem_33 zero_le_one (aux_sym_3679 (ql 13).le h_step_21240) ih.2⟩
  obtain ⟨⟨Θ, t1, t2⟩, aux_sym_9222⟩ := aux_sym_3383 p S κ U ((S.χ γ : ℤ_[p]) : ℚ_[p]) c T.odd
    (mono h_step_21240 (by simpa using pow_le_pow_of_le_one q0.le aux_sym_1323.le (by norm_num : 1 ≤ 14))) (aux_sym_10448.trans_lt (by norm_num))
    (sub_ne_zero.1 (norm_pos_iff.1 z0))
  have ap : ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, AuxStruct196 ε (B' * (S.up (ρ g) * B.map (S.a g)) - U ^ k) ∧
      ‖((S.χ γ : ℤ_[p]) : ℚ_[p]) ^ k - (S.χ g : ℤ_[p])‖ ≤ ε := fun g hg l ε e => by
    obtain ⟨aux_sym_696, ha, ha'⟩ := hc ε e
    obtain ⟨aux_sym_2733, hb, hb'⟩ := (T.aux_sym_9307 N hN).2.2.1 aux_sym_696 ha
    obtain ⟨M, hM, hM1, hM2⟩ := aux_lem_163 T B e hb
    obtain ⟨η, aux_sym_5940, hη⟩ := (T.aux_sym_9307 M hM).2.2.2
    obtain ⟨k, hk⟩ := aux_sym_9222 _ (min ε η) l (lt_min e aux_sym_5940)
    obtain ⟨g₁, h1, h2⟩ := hη (S.χ ((γ ^ k)⁻¹ * g)) (by
      have : (S.χ ((γ ^ k)⁻¹ * g)).1 - 1 = -(((S.χ γ ^ k)⁻¹).1 * ((S.χ γ).1 ^ k - (S.χ g).1)) := by
        rw [map_mul, map_inv, map_pow, mul_sub, ← Units.val_pow_eq_pow_val, Units.inv_mul, Units.val_mul, neg_sub]
      rw [this, norm_neg, norm_mul, PadicInt.norm_units, one_mul, PadicInt.norm_def]
      simpa using hk.trans (min_le_right _ _))
    have h_step_51705 := (hb' (hM1 h1)).1
    have h_step_42282 := N.pow_mem h_step_8605 k
    have hh : (γ ^ k)⁻¹ * g * g₁⁻¹ ∈ N ⊓ S.χ.ker := ⟨N.mul_mem (N.mul_mem (N.inv_mem h_step_42282) hg) (N.inv_mem h_step_51705), by
      show S.χ _ = 1
      rw [map_mul, ← h2, map_inv, mul_inv_cancel]⟩
    refine ⟨k, ?_, hk.trans (min_le_left _ _)⟩
    have x := aux_sym_10648 B B' g₁ ε e.le aux_sym_6562 aux_sym_6050 h_step_21784 (ha' _ (hb' (hM1 h1)).2) (hM2 _ h1)
    have y : S.up (ρ g₁) * B.map (S.a g₁) = B * (B' * (S.up (ρ g₁) * B.map (S.a g₁))) := by
      rw [← Matrix.mul_assoc B, aux_sym_6562, Matrix.one_mul]
    generalize B' * (S.up (ρ g₁) * B.map (S.a g₁)) = W at x y
    have := of_matrix_lem_33 e.le (aux_sym_9490 k).2 (of_matrix_lem_331 T (γ ^ k) (of_matrix_lem_331 T ((γ ^ k)⁻¹ * g * g₁⁻¹) x))
    generalize hh' : (γ ^ k)⁻¹ * g * g₁⁻¹ = h at this hh
    have eg : g = γ ^ k * (h * g₁) := by rw [← hh']; group
    rw [eg, aux_sym_7843 B _ h_step_42282 _ (N.mul_mem hh.1 h_step_51705), aux_sym_7843 B _ hh.1 _ h_step_51705, y, aux_lem_16729 S h, ← Matrix.mul_assoc _ (B.map _), aux_sym_3055 h hh, aux_lem_16729,
      ← Matrix.mul_assoc _ (B.map _), (aux_sym_9490 k).1, Matrix.mul_assoc B, ← Matrix.mul_assoc B', iB', Matrix.one_mul]
    rwa [aux_lem_15436, aux_lem_15436, matrix_eq_lem_238, matrix_eq_lem_238, Matrix.mul_sub, Matrix.mul_one] at this
  obtain ⟨AuxStruct65, hc', lc⟩ := T.aux_sym_4076 _ z0
  obtain ⟨M, hM, aux_sym_2908⟩ := (T.aux_sym_9307 N hN).2.2.1 AuxStruct65 hc'
  refine ⟨B * Θ * B', ⟨B, B', (‖S.z γ‖ ^ 2)⁻¹, M, hM, aux_sym_6562, fun g hg => ⟨fun i j k hk => ?_, ?_⟩⟩,
    of_matrix_lem_181 (by positivity) (of_matrix_lem_33 (by positivity) aux_sym_6050 t1) h_step_21784⟩
  · rw [Matrix.mul_assoc]
    suffices h : (B' * (S.up (ρ g) * B.map (S.a g))).map (S.a k) = B' * (S.up (ρ g) * B.map (S.a g)) from
      congrFun (congrFun h i) j
    refine sub_eq_zero.1 (aux_sym_11028 fun ε e => ?_)
    obtain ⟨n, a, -⟩ := ap g (aux_sym_2908 hg).1 (lc g (aux_sym_2908 hg).2) ε e
    have := aux_sym_60 (of_matrix_lem_331 T k a) a
    rwa [aux_lem_15436, aux_sym_6313 k (aux_sym_2908 hk).1 (lc k (aux_sym_2908 hk).2), sub_sub_sub_cancel_right] at this
  · have e : S.up (ρ g) * B.map (S.a g) * B' - 1 - S.z g • (B * Θ * B') =
        B * (B' * (S.up (ρ g) * B.map (S.a g)) - 1 - S.z g • Θ) * B' := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, aux_sym_6562, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
        Matrix.one_mul]
    rw [e]
    refine of_matrix_lem_181 (by positivity) (of_matrix_lem_33 (by positivity) aux_sym_6050 ?_) h_step_21784
    rcases (norm_nonneg (S.z g)).eq_or_lt with z | z
    · have z' : S.z g = 0 := norm_eq_zero.1 z.symm
      have : S.χ g = 1 := Units.ext (Subtype.ext (sub_eq_zero.1 z'))
      rw [aux_sym_3055 g ⟨(aux_sym_2908 hg).1, this⟩, iB', z']
      simpa using aux_sym_256 (le_refl (0 : ℝ))
    obtain ⟨n, a, b⟩ := ap g (aux_sym_2908 hg).1 (lc g (aux_sym_2908 hg).2) (‖S.z g‖ ^ 2) (by positivity)
    have aux_sym_7014 := (norm_le_of_prime_lem_15 S g).2
    have aux_sym_7635 : 1 ≤ ‖S.z γ‖⁻¹ := (one_le_inv₀ z0).2 (norm_le_of_prime_lem_15 S γ).2
    have x : ‖((S.χ γ : ℤ_[p]) : ℚ_[p]) ^ n - 1‖ ≤ ‖S.z g‖ := by
      rw [← sub_add_sub_cancel _ ((S.χ g : ℤ_[p]) : ℚ_[p])]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (b.trans (by nlinarith)) le_rfl)
    have := add (add (mono a (s := (‖S.z γ‖ ^ 2)⁻¹ * ‖S.z g‖ ^ 2) (le_mul_of_one_le_left (by positivity) (by
        rw [← inv_pow]; exact one_le_pow₀ aux_sym_7635)))
      (mono (t2 n) (by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity))))
      (mono (aux_lem_420 b t1) (by
        rw [mul_comm, ← inv_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ aux_sym_7635 two_ne_zero) (by positivity)))
    convert this using 1
    simp only [AuxNs2746.z, sub_smul]; abel
end aux_sym_6671.AuxNs3605.X
