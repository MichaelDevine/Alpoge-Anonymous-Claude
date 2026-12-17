import Proofs.Matrix.MatrixLocalRingRingHom2
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.AuxNs3190
open Matrix aux_sym_6671.L aux_sym_10 IsLocalRing
open aux_sym_7836 (AuxNs4060)
open aux_sym_4504 (aux_sym_2464)
variable {n l : ℕ} {H : AuxNs4060 n l} {Λ : AuxStruct24 l} {p ε : ℕ} {K F : Type} [Field K] [Field F] {ϱ h_step_25787 t : aux_sym_5046 n F}
theorem aux_mem_lem_1761 {O : ValuationSubring F} (γ : aux_sym_2617 H O.toSubring) (h : ϱ ∈ N H Λ O.toSubring) (e : ϱ * h_step_25787 = 1)
    (a : t ∈ T H O.toSubring) : ϱ * t * h_step_25787 ∈ T H O.toSubring := by
  have δ := (γ.map O.toSubring.subtype).d
  obtain ⟨w, m⟩ := aux_exists_lem_434 γ h
  have k := mul_mem (mul_mem h.1 (aux_sym_10.aux_lem_7219 a)) (inv_eq_right_inv e ▸ (aux_eq_lem_10691 δ.toAuxStruct77 h.1).1)
  exact δ.tor (aux_lem_5962 δ.toAuxStruct77 k) (aux_eq_lem_10691 δ.toAuxStruct77 k).2.1 ((m.aux_decl_130 e).aux_sym_76 (m.mul (aux_lem_4425 a))) fun i => aux_sym_10.aux_mem_lem_2079 γ.d.two k i i
theorem ring_hom_mem_lem_4 (γ : aux_sym_2617 H F) (τ : F ≃+* F) (h : ϱ ∈ G H Λ ⊤) (a : ϱ⁻¹ * ϱ.map τ ∈ N H Λ ⊤) {c : ℕ} (d : n.factorial ∣ c) :
    ϱ⁻¹ * ϱ.map (τ ^ c : F ≃+* F) ∈ T H ⊤ := by
  obtain ⟨h1, h2, -⟩ := aux_eq_lem_10691 γ.d.toAuxStruct77 h
  obtain ⟨a1, w, m, -⟩ := γ.d.aux_mem_lem_177 a
  have k := mul_mem h1 (mem_of_ring_hom_subring_lem ((τ ^ c : F ≃+* F) : F →+* F) γ.d.two (fun _ _ => trivial) h)
  refine γ.d.tor (aux_lem_5962 γ.d.toAuxStruct77 k) (aux_eq_lem_10691 γ.d.toAuxStruct77 k).2.1 (fun i j f => aux_sym_6917 τ h2 m c i j fun z => f (sub_eq_zero.2 ?_))
    fun _ => trivial
  rw [z, Module.End.pow_apply]
  exact Function.IsPeriodicPt.trans_dvd (aux_sym_5201 H.wt w.injective (fun a => (m.ex γ.d.toAuxStruct77 a1 a).imp fun _ => And.left) j) d
variable (E : aux_sym_2464 p ε K F)
theorem aux_sym_1111 (j : ℕ) : (∀ a, E.ι ((E.σ ^ j : K ≃+* K) a) = (E.s ^ j : F ≃+* F) (E.ι a)) ∧ (E.s ^ j : F ≃+* F) E.v = E.v ∧
    (∀ a, E.σ a = a → (E.σ ^ j : K ≃+* K) a = a) ∧ ∀ a, (E.s ^ j : F ≃+* F) a = E.s^[j] a := by
  induction j with
  | zero => exact ⟨fun _ => rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩
  | succ j ih =>
    rw [pow_succ', pow_succ', Function.iterate_succ']
    exact ⟨fun a => (E.aux_sym_7594.1 _).symm.trans (congrArg E.s (ih.1 a)), (congrArg E.s ih.2.1).trans E.aux_sym_7594.2.1,
      fun a h => (congrArg E.σ (ih.2.2.1 a h)).trans h, fun a => congrArg E.s (ih.2.2.2 a)⟩
theorem aux_decl_111 {u : Fˣ} (h : u ∈ E.O.toSubring.toSubmonoid.units) {j : ℕ} (e : (E.s ^ j : F ≃+* F) u = u) :
    E.v⁻¹.1 * (u.1 ^ (p ^ j - 1) - 1) ∈ E.O := by
  have k : ∀ j, ∀ x : E.O, ∃ y : E.O, y.1 = E.s^[j] x ∧ residue E.O y = residue E.O x ^ p ^ j := fun j x => by
    induction j with
    | zero => exact ⟨x, rfl, by simp⟩
    | succ j ih =>
      obtain ⟨y, a, b⟩ := ih
      refine ⟨⟨_, (E.iso _).1.2 y.2⟩, by rw [Function.iterate_succ_apply', ← a], ?_⟩
      rw [pow_succ, pow_mul, ← b, ← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, aux_lem_21176 E.aux_sym_7164.2.1]
      have := ((E.iso _).2.2 y.2).1
      rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val] at this
  obtain ⟨y, a, b⟩ := k j ⟨u.1, h.1⟩
  rw [eq_comm, ← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, aux_lem_21176 E.aux_sym_7164.2.1] at b
  refine (aux_iff_lem_1376 (A := E.O.toSubring) h).1 ?_
  rw [mul_assoc, sub_mul, pow_sub_one_mul (pow_pos E.aux_sym_7164.2.2.2.2.1.pos j).ne', one_mul]
  nth_rw 2 [← e]
  rwa [(aux_sym_1111 E j).2.2.2, ← a]
theorem ring_hom_mem_of_subring_lem (γ : aux_sym_2617 H E.W.toSubring) {g y b : aux_sym_5046 n K} {m : ℕ → Fin l → ℤ} (h : ϱ ∈ G H Λ ⊤) (aux_sym_6713 : g ∈ G H Λ ⊤)
    (a : ϱ⁻¹ * ϱ.map E.s ∈ N H Λ E.O.toSubring) (bs : b.map E.σ = b) (aux_sym_2778 : g⁻¹ * (y * g).map E.σ ∈ G H Λ E.W.toSubring)
    (y2 : ϱ⁻¹ * y.map E.ι * ϱ ∈ T H E.O.toSubring) (h_step_28263 : ϱ⁻¹ * y.map E.ι * ϱ * aux_sym_2003 H (aux_decl_268 E m) = ϱ⁻¹ * b.map E.ι * ϱ)
    (pl : ∀ j ∈ G H Λ (⊤ : Subring K), aux_sym_8690 E.O.toSubring E.v (ϱ⁻¹ * j.map E.ι * ϱ) 1 → g⁻¹ * j * g ∈ G H Λ E.W.toSubring)
    {c : ℕ} (hc : c = n.factorial * ε.factorial) : g⁻¹ * g.map (E.σ ^ (c * (p ^ c - 1)) : K ≃+* K) ∈ G H Λ E.W.toSubring := by
  have h_step_28931 := (aux_sym_8570 E γ).d.toAuxStruct77
  have h_step_31654 := (aux_sym_10862 E γ).d.toAuxStruct77
  obtain ⟨r1, r2, aux_sym_1252⟩ := aux_eq_lem_10691 h_step_31654 h
  obtain ⟨g1, g2, aux_sym_8244⟩ := aux_eq_lem_10691 h_step_28931 aux_sym_6713
  have cs : ∀ M : aux_sym_5046 n K, (M.map (E.σ ^ c : K ≃+* K)).map E.ι = (M.map E.ι).map (E.s ^ c : F ≃+* F) := fun M =>
    Matrix.ext fun _ _ => (aux_sym_1111 E c).1 _
  have fx : ∀ M : aux_sym_5046 n K, ϱ⁻¹ * M.map E.ι * ϱ ∈ T H ⊤ → (ϱ⁻¹ * M.map E.ι * ϱ).map (E.s ^ c : F ≃+* F) =
      ϱ⁻¹ * (M.map (E.σ ^ c : K ≃+* K)).map E.ι * ϱ := fun M d => by
    have := congrArg (· * (ϱ⁻¹.map (E.s ^ c : F ≃+* F) * ϱ)) (aux_eq_lem_8977 (ring_hom_mem_lem_4 (aux_sym_10862 E γ) E.s h ⟨aux_sym_5971 le_top a.1, a.2⟩ (c := c)
      (hc ▸ dvd_mul_right _ _)) (mem_of_subring_lem_20 ((E.s ^ c : F ≃+* F) : F →+* F) (fun _ _ => trivial) d))
    simp only [RingHom.coe_coe, mul_assoc, aux_decl_336 (aux_eq_lem_13814 (E.s ^ c : F ≃+* F) r2), aux_sym_1252, mul_one] at this
    rw [mul_assoc ϱ⁻¹, ← this, cs]
    simp only [Matrix.map_mul, mul_assoc, aux_decl_336 (aux_eq_lem_13814 (E.s ^ c : F ≃+* F) r2)]
  have z : (E.s ^ c : F ≃+* F) E.ζ = E.ζ := by
    have := NeZero.of_pos E.aux_sym_7164.2.2.2.2.2
    obtain ⟨i, hi⟩ : E.ζ.1 ∈ Set.range fun i : Fin ε => E.ζ.1 ^ i.1 :=
      ((aux_sym_168 E).eq_pow_of_pow_eq_one (aux_sym_168 E).1).elim fun i h => ⟨⟨i, h.1⟩, h.2⟩
    rw [(aux_sym_1111 E c).2.2.2, ← hi]
    exact Function.IsPeriodicPt.trans_dvd (aux_sym_5201 (fun i : Fin ε => E.ζ.1 ^ i.1) E.s.injective (fun i =>
      ((aux_sym_168 E).eq_pow_of_pow_eq_one (by rw [← map_pow, pow_right_comm, (aux_sym_168 E).1, one_pow, map_one])).elim
        fun i h => ⟨⟨i, h.1⟩, h.2⟩) i) (hc ▸ dvd_mul_left _ _)
  have aux_sym_9215 : y.map (E.σ ^ c : K ≃+* K) = y := by
    have := congrArg (·.map (E.s ^ c : F ≃+* F)) h_step_28263
    beta_reduce at this
    rw [Matrix.map_mul, fx y (aux_mem_lem_1216 y2), fx b (h_step_28263 ▸ mul_mem (aux_mem_lem_1216 y2) (aux_sym_10577 _)),
      show b.map (E.σ ^ c : K ≃+* K) = b from Matrix.ext fun i j => (aux_sym_1111 E c).2.2.1 _ (aux_sym_6188 bs i j), ← h_step_28263,
      show (aux_sym_2003 H (aux_decl_268 E m)).map (E.s ^ c : F ≃+* F) = aux_sym_2003 H (aux_decl_268 E m) by
        rw [aux_sym_2003, diagonal_map (map_zero _)]
        simp only [finset_prod_eq_lem_6, aux_sym_5578, Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀, Units.val_neg, map_neg,
          Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, z, (aux_sym_1111 E c).2.1]] at this
    exact map_injective E.ι.injective ((IsUnit.of_mul_eq_one _ aux_sym_1252).mul_left_cancel ((IsUnit.of_mul_eq_one _ r2).mul_right_cancel
      ((IsUnit.of_mul_eq_one _ (aux_eq_lem_13438 _)).mul_right_cancel this)))
  have sg : ∀ {M}, M ∈ G H Λ E.W.toSubring → ∀ j : ℕ, M.map (E.σ ^ j : K ≃+* K) ∈ G H Λ E.W.toSubring := fun a j => by
    induction j with
    | zero => exact a
    | succ j ih => rw [pow_succ']; exact mem_of_ring_hom_subring_lem (E.σ : K →+* K) h_step_28931.two (aux_sym_8799 E) ih
  have k : ∀ j : ℕ, ∃ u : aux_sym_5046 n K, g⁻¹ * u * g.map (E.σ ^ j : K ≃+* K) ∈ G H Λ E.W.toSubring ∧
      ϱ⁻¹ * u.map E.ι * ϱ ∈ T H E.O.toSubring ∧ u.map (E.σ ^ c : K ≃+* K) = u := fun j => by
    induction j with
    | zero => exact ⟨1, by rw [mul_one]; exact aux_sym_8244.symm ▸ one_mem _, by
        rw [Matrix.map_one _ E.ι.map_zero E.ι.map_one, mul_one, aux_sym_1252]; exact one_mem _, Matrix.map_one _ (map_zero _) (map_one _)⟩
    | succ j ih =>
      obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := ih
      refine ⟨(y * u).map E.σ, ?_, ?_, ?_⟩
      · convert mul_mem aux_sym_2778 (mem_of_ring_hom_subring_lem (E.σ : K →+* K) h_step_28931.two (aux_sym_8799 E) u1) using 1
        simp only [Matrix.map_mul, mul_assoc, RingHom.coe_coe, aux_decl_336 (aux_eq_lem_13814 E.σ g2), pow_succ']
        rfl
      · convert aux_mem_lem_1761 (aux_sym_5207 E γ) a (aux_eq_lem_16063 aux_sym_1252 (aux_eq_lem_13814 E.s r2)) (mem_of_subring_lem_20 (E.s : F →+* F) (fun a => (E.iso a).1.2) (mul_mem y2 aux_sym_8753)) using 1
        simp only [Matrix.map_mul, mul_assoc, RingHom.coe_coe, aux_decl_336 (aux_eq_lem_13814 E.s r2), aux_sym_8737]
      · rw [show ((y * u).map E.σ).map (E.σ ^ c : K ≃+* K) = ((y * u).map (E.σ ^ c : K ≃+* K)).map E.σ from
          Matrix.ext fun _ _ => DFunLike.congr_fun ((pow_succ E.σ c).symm.trans (pow_succ' E.σ c)) _,
          Matrix.map_mul (f := (E.σ ^ c : K ≃+* K)), aux_sym_9215, aux_sym_10939]
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := k c
  have aux_sym_5555 : ∀ j : ℕ, g⁻¹ * u ^ j * g.map (E.σ ^ (c * j) : K ≃+* K) ∈ G H Λ E.W.toSubring ∧
      ϱ⁻¹ * (u ^ j).map E.ι * ϱ = (ϱ⁻¹ * u.map E.ι * ϱ) ^ j ∧ (u ^ j).map (E.σ ^ c : K ≃+* K) = u ^ j := fun j => by
    induction j with
    | zero => exact ⟨by rw [pow_zero, mul_one]; exact aux_sym_8244.symm ▸ one_mem _, by
        rw [pow_zero, Matrix.map_one _ E.ι.map_zero E.ι.map_one, mul_one, aux_sym_1252, pow_zero], Matrix.map_one _ (map_zero _) (map_one _)⟩
    | succ j ih =>
      refine ⟨?_, by rw [pow_succ', pow_succ', ← ih.2.1]; simp only [Matrix.map_mul, mul_assoc, aux_decl_336 r2],
        by rw [pow_succ', Matrix.map_mul, aux_sym_10939, ih.2.2]⟩
      convert mul_mem u1 (sg ih.1 c) using 1
      rw [mul_add_one c, add_comm (c * j), pow_add E.σ]
      simp only [Matrix.map_mul, mul_assoc, aux_decl_336 (aux_eq_lem_13814 (E.σ ^ c : K ≃+* K) g2), pow_succ', ih.2.2]
      rfl
  obtain ⟨aux_sym_1323, -, aux_sym_1492⟩ := aux_eq_lem_10691 h_step_28931 (pl (u ^ (p ^ c - 1)) (pow_mem (aux_lem_18527 (aux_sym_8570 E γ) E.ι (by
    have := mul_mem (mul_mem h (aux_sym_10.aux_lem_7219 (aux_mem_lem_1216 aux_sym_8753))) r1
    rwa [mul_assoc ϱ⁻¹, aux_decl_336 r2, mul_assoc _ ϱ, r2, mul_one] at this)) _) (by
      have f := fx u (aux_mem_lem_1216 aux_sym_8753)
      obtain ⟨d, d1, d2⟩ := aux_sym_5469.1 aux_sym_8753
      rw [aux_sym_10939, d2] at f
      rw [(aux_sym_5555 _).2.1, d2, aux_sym_2003, diagonal_pow, aux_sym_8690, ← diagonal_one, diagonal_sub, ← diagonal_smul]
      refine aux_iff_lem_981.2 fun i j => ?_
      rw [diagonal_apply]
      split_ifs
      · exact aux_decl_111 E (aux_sym_4035 d1 _) (by simpa [aux_sym_2003] using aux_sym_6188 f i i)
      · exact zero_mem _))
  have := mul_mem aux_sym_1323 (aux_sym_5555 (p ^ c - 1)).1
  rwa [← aux_decl_336 g2 (g.map _), ← mul_assoc _ g, aux_decl_336 aux_sym_1492] at this
theorem aux_sym_216 : aux_sym_4504.auxDef_2713 := fun la ta n l H σ => by
  obtain ⟨c0, p0, h0⟩ := σ.aux_sym_9587
  obtain ⟨c1, -, h1⟩ := la n l H σ
  obtain ⟨c2, -, h2⟩ := ta n l H σ
  refine ⟨c0 + c1 + c2, by omega, fun Λ p ε K F _ _ E μ b ϱ hp c hb bs h d a => ?_⟩
  have pr := E.aux_sym_7164.2.2.2.2.1
  have u : ∀ c < p, IsUnit (c.factorial : E.W.toSubring) := fun c f => aux_sym_1175 E (pr.coprime_iff_not_dvd.2 fun z =>
    (pr.dvd_factorial.1 z).not_gt f).symm
  have γ : aux_sym_2617 H E.W.toSubring := ⟨(h0 c0 le_rfl _ (u _ (by omega))).1, (h0 c0 le_rfl _ (u _ (by omega))).2⟩
  have h_step_28931 := (aux_sym_8570 E γ).d.toAuxStruct77
  have h_step_31654 := (aux_sym_10862 E γ).d.toAuxStruct77
  have h_step_42162 := aux_sym_5207 E γ
  obtain ⟨r1, r2, aux_sym_1252⟩ := aux_eq_lem_10691 h_step_31654 h
  obtain ⟨w, m, hw, m1, aux_sym_1112, aux_sym_9946, ⟨s, s1, w', s2, aux_sym_7098⟩, g, aux_sym_6713, ν, hν, ⟨k, aux_sym_5336, r⟩, y, aux_sym_2778, y2, h_step_28263⟩ := aux_lem_22678 E γ
    (aux_sym_9921 E γ (u c2 (by omega)) (aux_sym_1175 E (Nat.coprime_of_lt_prime E.aux_sym_7164.2.2.2.2.2.ne' (by omega) pr).symm) h2)
    (of_local_ring_ring_hom_lem E γ (u c1 (by omega)) h1) (by omega) c hb bs h r2 d (a _ (.inl rfl)) (a _ (.inr rfl))
  obtain ⟨g1, g2, aux_sym_8244⟩ := aux_eq_lem_10691 h_step_28931 aux_sym_6713
  obtain ⟨aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := aux_eq_lem_10691 h_step_31654 aux_sym_5336
  have h_step_18029 := aux_eq_lem_16063 (aux_eq_lem_1721 (H := H) ν E.v) aux_sym_3657
  have r' : ϱ⁻¹ = k⁻¹ * H.aux_sym_9569 (-ν) E.v * g⁻¹.map E.ι := inv_eq_right_inv (r ▸ aux_eq_lem_16063 (aux_eq_lem_13814 E.ι g2) h_step_18029)
  obtain ⟨t, t1, t2, k₀, aux_sym_9222, aux_sym_8421, z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_sym_5 E h_step_18029 (w := w) (by
    rwa [r', r, Matrix.map_mul, aux_sym_9729, mul_assoc, aux_decl_336 (aux_eq_lem_13814 E.ι aux_sym_8244)] at hw) γ hν aux_sym_5336 rfl m1 aux_sym_1112 aux_sym_9946 (fun i f => f.2) (by omega)
  replace aux_sym_9222 := aux_lem_12449 inf_le_left aux_sym_9222
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_eq_lem_10691 h_step_28931 (mul_mem aux_sym_9222 s1)
  have sg : ∀ {M}, M ∈ G H Λ E.W.toSubring → M.map E.σ ∈ G H Λ E.W.toSubring := mem_of_ring_hom_subring_lem (E.σ : K →+* K) h_step_28931.two (aux_sym_8799 E)
  have pl : ∀ j ∈ G H Λ (⊤ : Subring K), aux_sym_8690 E.O.toSubring E.v (ϱ⁻¹ * j.map E.ι * ϱ) 1 →
      (g * (k₀ * s))⁻¹ * j * (g * (k₀ * s)) ∈ G H Λ E.W.toSubring := fun j a b => by
    have := mul_mem (mul_mem aux_sym_1323 (aux_decl_306 E γ hν (mul_mem (mul_mem g1 a) aux_sym_6713) (by
      have := b.aux_sym_4629 (aux_mem_lem_800 h_step_42162 aux_sym_5336) (aux_mem_lem_800 h_step_42162 aux_sym_5555)
      rw [mul_one, aux_sym_3657, r', r] at this
      simpa only [aux_eq_lem_5002, Matrix.map_mul, mul_assoc, aux_decl_336 aux_sym_3657, aux_sym_3657, mul_one] using this))) (mul_mem aux_sym_9222 s1)
    rw [Matrix.mul_inv_rev g]
    simpa only [mul_assoc] using this
  have h1 := mul_mem aux_sym_6713 (aux_sym_5971 le_top (mul_mem aux_sym_9222 s1))
  have f : b * g = y * g * t := map_injective E.ι.injective ((IsUnit.of_mul_eq_one _ aux_sym_1252).mul_left_cancel
    ((IsUnit.of_mul_eq_one _ h_step_18029).mul_right_cancel (show ϱ⁻¹ * Matrix.map _ _ * _ = ϱ⁻¹ * Matrix.map _ _ * _ by
      rw [Matrix.map_mul, ← mul_assoc ϱ⁻¹, mul_assoc _ (g.map _), ← r, ← h_step_28263, Matrix.map_mul, Matrix.map_mul, t2, mul_assoc ϱ⁻¹ _ (_ * k),
        mul_assoc _ _ (_ * k), mul_assoc _ _ (_ * k), mul_eq_one_comm.1 h_step_18029, mul_one, ← mul_assoc (_ * g.map _), mul_assoc _ (g.map _), ← r]
      simp only [mul_assoc])))
  obtain ⟨aux_sym_9858, aux_sym_4813, aux_sym_2697⟩ := aux_eq_lem_10691 h_step_31654 (aux_mem_lem_2546 E γ s1)
  have aux_sym_6329 : aux_sym_87 H w' (s.map E.ι) := fun i j f => (congrArg E.ι (s2 i j f)).trans E.ι.map_zero
  refine ⟨_, h1, ⟨_, mul_mem (mul_mem aux_sym_1323 aux_sym_2778) (sg (mul_mem (aux_lem_12449 inf_le_left aux_sym_8421) s1)), ?_⟩, aux_iff_lem_981 (A := E.O.toSubring)
    (M := (p : F) • _).1 ?_, fun j a b => pl j a (aux_iff_lem_235.1 b), ring_hom_mem_of_subring_lem E γ h h1 (a _ (.inl rfl)) bs ?_ y2 h_step_28263 pl rfl, s.map E.ι,
    ⟨aux_sym_5971 le_top (aux_mem_lem_2546 E γ s1), fun j f => (aux_sym_6329.ex h_step_31654 (aux_mem_lem_2546 E γ s1) j).imp fun i e => aux_sym_6329.aux_sym_139 f e.1⟩, _,
    mul_mem (mul_mem (aux_mem_lem_2546 E γ aux_sym_1323) (aux_lem_12449 inf_le_left aux_sym_7014)) (aux_mem_lem_2546 E γ s1), aux_iff_lem_235.2 ?_, ?_⟩
  · rw [← aux_eq_lem_16576 E μ, Matrix.mul_inv_rev g, ← bs]
    simp only [mul_assoc, ← Matrix.map_mul, s2.aux_sym_9569 aux_sym_7098, aux_decl_336 (aux_eq_lem_9752 _ _)]
    rw [← mul_assoc b, f, mul_assoc, mul_assoc]
  · rw [r', Matrix.map_mul, mul_assoc, aux_decl_336 (aux_eq_lem_13814 E.ι aux_sym_8244), ← smul_mul_assoc, ← mul_smul_comm]
    refine mul_mem (mul_mem (aux_mem_lem_800 h_step_42162 aux_sym_5555) (aux_iff_lem_981.2 fun i j => ?_)) (aux_mem_lem_800 h_step_42162 (aux_mem_lem_2546 E γ (mul_mem aux_sym_9222 s1)))
    rw [AuxNs4060.aux_sym_9569, Matrix.smul_apply, diagonal_apply]
    split_ifs
    · rw [smul_eq_mul, ← E.aux_sym_7164.2.2.2.1, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_add]
      exact ((aux_sym_1959 E.aux_sym_7164.2.1).pow _).2 (by rw [dotProduct_neg]; have := abs_le.1 (hν i); omega)
    · simp
  · rw [Matrix.mul_inv_rev g]
    simpa only [Matrix.map_mul, mul_assoc] using mul_mem (mul_mem aux_sym_1323 aux_sym_2778) (sg (mul_mem aux_sym_9222 s1))
  · have := aux_sym_619.aux_sym_4629 (aux_mem_lem_800 h_step_42162 (aux_mem_lem_2546 E γ aux_sym_1323)) (aux_mem_lem_800 h_step_42162 (aux_mem_lem_2546 E γ s1))
    rwa [mul_assoc _ (k₀.map _), ← Matrix.map_mul, aux_eq_lem_13814 E.ι aux_sym_4257] at this
  · convert aux_lem_5231 aux_sym_6329 aux_sym_4813 aux_sym_2634 aux_sym_7098 using 1
    rw [Matrix.mul_inv_rev ϱ, r', Matrix.map_mul]
    generalize k₀ * s = x at aux_sym_1492
    simp only [mul_assoc, aux_decl_336 (aux_eq_lem_13814 E.ι aux_sym_8244), aux_decl_336 (aux_eq_lem_13814 E.ι aux_sym_1492)]
end aux_sym_6671.aux_sym_5566.AuxNs3190
