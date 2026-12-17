import Proofs.Polynomial.PolyMatrixLocalRing4
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.AuxNs3190
open Matrix aux_sym_6671.L aux_sym_10 IsLocalRing
open aux_sym_7836 (AuxNs4060)
open aux_sym_4504 (aux_sym_2464)
variable {n l : ℕ} {H : AuxNs4060 n l} {Λ Λ' : AuxStruct24 l} {ν μ μ' η : Fin l → ℤ} {w : auxDef_3015 l}
theorem aux_sym_5201 {α : Type} {N : ℕ} (φ : Fin N → α) {f : α → α} (i : Function.Injective f) (m : ∀ a, f (φ a) ∈ Set.range φ) (a) :
    f^[N.factorial] (φ a) = φ a := by
  classical
  have h : Set.MapsTo f (Set.range φ) (Set.range φ) := Set.forall_mem_range.2 m
  exact (h.coe_iterate_restrict ⟨_, a, rfl⟩ _).symm.trans (congrArg Subtype.val
    ((Function.isPeriodicPt_factorial_card_of_mem_periodicPts ((h.restrict_inj.2 i.injOn).mem_periodicPts ⟨_, a, rfl⟩)).trans_dvd
      (Nat.factorial_dvd_factorial ((Fintype.card_range_le φ).trans_eq (Fintype.card_fin N)))))
theorem aux_eq_lem_14857 (σ : Std H) {ω : aux_decl_845 l} (h : ∀ a, ω (H.wt a) = H.wt a) : ω = 1 := LinearMap.pi_ext' fun k => LinearMap.ext_ring (by
  obtain ⟨a, e⟩ := σ.base.1 k
  exact (e ▸ h a : ω (Pi.single k 1) = Pi.single k 1))
theorem aux_sym_4076 {ω : aux_decl_845 l} {e : ℕ} (e0 : 0 < e) (h : ω ^ e = 1) : ∃ χ, (∀ v, ω v ⬝ᵥ χ = v ⬝ᵥ χ) ∧
    ∀ μ, (∀ v, ω v ⬝ᵥ μ = v ⬝ᵥ μ) → ∀ a, H.wt a ⬝ᵥ χ = 0 → H.wt a ⬝ᵥ μ = 0 := by
  obtain ⟨Ω, h_step_54887⟩ : ∃ Ω, Ω = ∑ i ∈ Finset.range e, ω ^ i := ⟨_, rfl⟩
  obtain ⟨χ, a⟩ := gen (fun a : {a // Ω (H.wt a) ≠ 0} => Ω (H.wt a)) fun a => a.2
  have b : ∀ v, v ⬝ᵥ (fun k => Ω (Pi.single k 1) ⬝ᵥ χ) = Ω v ⬝ᵥ χ := fun v => by
    conv_rhs => rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_dotProduct, smul_eq_mul]
  refine ⟨fun k => Ω (Pi.single k 1) ⬝ᵥ χ, fun v => ?_, fun μ c i d => ?_⟩
  · rw [b, b, ← Module.End.mul_apply, h_step_54887, Finset.sum_mul]
    simp only [← pow_succ, h_step_24908 (ω ^ ·) (h.trans (pow_zero ω).symm)]
  have f : ∀ j v, (ω ^ j) v ⬝ᵥ μ = v ⬝ᵥ μ := fun j v => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Module.End.mul_apply, c, ih]
  have := congrArg (· ⬝ᵥ μ) (show Ω (H.wt i) = 0 from by_contra fun z => a ⟨i, z⟩ (b _ ▸ d))
  simpa [h_step_54887, LinearMap.sum_apply, sum_dotProduct, f, e0.ne'] using this
section
variable {R : Type} [CommRing R] {A : Subring R} {g g' u u' M : aux_sym_5046 n R}
theorem aux_eq_lem_10691 (γ : AuxStruct77 H R) (h : g ∈ G H Λ A) : g⁻¹ ∈ G H Λ A ∧ g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 :=
  let ⟨_, a, e⟩ := aux_lem_3476 γ h; (inv_eq_right_inv e).symm ▸ ⟨a, e, mul_eq_one_comm.1 e⟩
theorem aux_eq_lem_13814 {R' : Type} [CommRing R'] {Φ : Type} [FunLike Φ R R'] [RingHomClass Φ R R'] (φ : Φ) (e : g * g' = 1) :
    g.map φ * g'.map φ = 1 := by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero φ) (map_one φ)]
theorem aux_decl_336 (e : g * g' = 1) (M : aux_sym_5046 n R) : g * (g' * M) = M := by rw [← mul_assoc, e, one_mul]
theorem aux_sym_6917 (τ : R ≃+* R) (e : g * g' = 1) (h : aux_sym_87 H w (g' * g.map τ)) (j : ℕ) :
    ∀ a b, H.wt a ≠ (aux_sym_261 w ^ j) (H.wt b) → (g' * g.map (τ ^ j : R ≃+* R)) a b = 0 := by
  induction j with
  | zero => exact fun a b f => (aux_sym_6188 (mul_eq_one_comm.1 e) a b).trans (one_apply_ne fun z => f (by rw [z]; rfl))
  | succ j ih =>
    intro a b f
    rw [show g' * g.map (τ ^ (j + 1) : R ≃+* R) = g' * g.map τ * (g' * g.map (τ ^ j : R ≃+* R)).map τ by
      rw [Matrix.map_mul, mul_assoc, aux_decl_336 (aux_eq_lem_13814 τ e), pow_succ']; rfl, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases k : H.wt c = (aux_sym_261 w ^ j) (H.wt b)
    · rw [h a c (by rw [k]; rwa [pow_succ'] at f), zero_mul]
    · rw [map_apply, ih c b k, map_zero, mul_zero]
theorem aux_decl_588 (γ : AuxStruct77 H R) {a b c : aux_sym_5046 n R} (h : u ∈ aux_sym_10408 H Λ ⊤ η) (h' : u' ∈ aux_sym_10408 H Λ ⊤ η) (p : a ∈ G H (aux_sym_1389 Λ η) ⊤)
    (q : b ∈ G H (aux_sym_1389 Λ η) ⊤) (r : c ∈ G H (aux_sym_1389 Λ η) ⊤) (t : R) (k : t • (a * u * b * u' * c) ∈ aux_sym_8909 A) : t • (a * b * c) ∈ aux_sym_8909 A := by
  obtain ⟨a1, a2, a3⟩ := aux_eq_lem_10691 γ p
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_eq_lem_10691 γ (mul_mem p q)
  have s := aux_mem_lem_1235 (mul_mem (mul_mem p q) r)
  have := aux_mem_lem_1909 (S'' := {v | v ⬝ᵥ η ≠ 0}) ((aux_sym_4018 γ).1 (mul_mem (aux_mem_lem_2296 γ p a1 a2 h) (aux_mem_lem_2296 γ (mul_mem p q) aux_sym_8407 aux_sym_6691 h'))).2 s
    fun v f w f' => by simpa [add_dotProduct, (aux_iff_lem_1787.1 f').2] using f.2.ne'
  rw [sub_mul, one_mul, mul_assoc (a * u * _), mul_assoc (a * b * u'), aux_decl_336 aux_sym_5404, mul_assoc (a * u), mul_assoc a b u',
    mul_assoc a _ c, aux_decl_336 a3, ← mul_assoc, ← mul_assoc] at this
  refine aux_iff_lem_981.2 fun i j => (eq_or_ne ((H.wt i - H.wt j) ⬝ᵥ η) 0).elim (fun z => ?_) fun z => ?_
  · rw [Matrix.smul_apply, ← sub_eq_zero.1 (this i j (not_not.2 z))]
    exact aux_iff_lem_981.1 k i j
  · rw [Matrix.smul_apply, s i j fun f => z f.2, smul_zero]
    exact zero_mem _
theorem aux_lem_5231 (h : aux_sym_87 H w g) (e : g * g' = 1) (k : M ∈ AuxStruct242 H R (aux_sym_10149 μ')) (d : ∀ v, w v ⬝ᵥ μ' = v ⬝ᵥ μ) : aux_sym_4504.AuxNs6441 H μ (g' * M * g) :=
  fun i j f => Matrix.mul_apply.trans (Finset.sum_eq_zero fun b _ => by
    by_cases p : H.wt b = w (H.wt j)
    · refine mul_eq_zero_of_left (Matrix.mul_apply.trans (Finset.sum_eq_zero fun a _ => ?_)) _
      by_cases q : H.wt i = w.symm (H.wt a)
      · refine mul_eq_zero_of_right _ (k a b fun z => f.not_ge ?_)
        rw [← d, ← d (H.wt i), q, w.apply_symm_apply, ← p, ← sub_nonneg, ← sub_dotProduct]
        exact z
      · rw [h.aux_decl_130 e i a q, zero_mul]
    · rw [h b j p, mul_zero])
end
variable {p ε : ℕ} {K F : Type} [Field K] [Field F]
section
variable {O : ValuationSubring K} {ϖ : Kˣ} {g g' b t : aux_sym_5046 n K} (γ : aux_sym_2617 H O.toSubring)
include γ
theorem aux_eq_lem_11744 (η) (h : g ∈ G H Λ ⊤) : ∃ u ∈ aux_sym_10408 H Λ ⊤ η, ∃ m ∈ G H (aux_sym_1389 Λ η) ⊤, ∃ k ∈ G H Λ O.toSubring, g = u * m * k := by
  obtain ⟨ρ, a, b, -⟩ := γ.d.aux_sym_8325.refine η
  obtain ⟨u, u1, t, t1, k, aux_sym_5336, rfl⟩ := γ.d.aux_sym_5282 (fun i c _ => a i c) h
  obtain ⟨u, aux_sym_8753, m, m1, rfl⟩ := (γ.map O.toSubring.subtype).d.toAuxStruct77.aux_le_lem_4764 (Λ' := aux_sym_1389 Λ η) (fun _ => aux_iff_lem_1787.1)
    (fun _ p q => aux_iff_lem_1787.2 ⟨p, q⟩) b u1
  exact ⟨u, aux_sym_8753, _, mul_mem m1 (aux_sym_10.aux_lem_7219 t1), k, aux_sym_5336, by rw [mul_assoc u]⟩
theorem aux_exists_lem_434 (h : g ∈ N H Λ O.toSubring) : ∃ w, aux_sym_87 H w g :=
  ((γ.map O.toSubring.subtype).d.aux_mem_lem_177 ⟨aux_sym_5971 le_top h.1, h.2⟩).2.imp fun _ => And.left
variable (φ : aux_sym_10328 O ϖ)
include φ
theorem aux_sym_255 (c : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (hb : AuxNs2424.AuxNs6111 H Λ O.toSubring ϖ μ b) (h : g ∈ G H Λ ⊤)
    (k : g⁻¹ * b * g ∈ G H (aux_sym_1389 Λ η) ⊤) : ∃ μ', AuxStruct224 H (aux_sym_1389 Λ η) O.toSubring ϖ (g⁻¹ * b * g) μ' ∧ (∀ i, |H.wt i ⬝ᵥ μ'| ≤ 1) ∧
      ∃ s ∈ G H Λ O.toSubring, ∃ w, aux_sym_87 H w s ∧ ∀ v, w v ⬝ᵥ μ' = v ⬝ᵥ μ := by
  have δ := (γ.map O.toSubring.subtype).d.toAuxStruct77
  obtain ⟨g1, g2, aux_sym_8244⟩ := aux_eq_lem_10691 δ h
  obtain ⟨u, u1, m, m1, y, aux_sym_2778, e⟩ := aux_eq_lem_11744 γ η g1
  obtain ⟨u', aux_sym_8753, aux_sym_10939⟩ := aux_lem_11867 δ u1
  obtain ⟨aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ := aux_eq_lem_10691 δ m1
  obtain ⟨y2, h_step_28263, -⟩ := aux_eq_lem_10691 δ aux_sym_2778
  obtain ⟨μ', -, aux_sym_5336, a1, aux_sym_5555, a2, f⟩ := γ.d.aux_lem_23323 φ (mul_mem (mul_mem aux_sym_1112 k) m1)
  have le : ∀ {k}, k ∈ G H (aux_sym_1389 Λ η) O.toSubring → k ∈ aux_sym_8909 O.toSubring := aux_mem_lem_800 γ
  have t1 : AuxStruct224 H (aux_sym_1389 Λ η) O.toSubring ϖ (g⁻¹ * b * g) μ' := by
    have := AuxStruct224.aux_sym_4629 φ δ aux_sym_1112 aux_sym_3185 (((AuxStruct224.G (aux_eq_lem_10691 δ a1).1).aux_lem_2609 (.aux_sym_9569 μ')).aux_lem_12219 (.G (aux_eq_lem_10691 δ a2).1))
    rwa [f, mul_assoc aux_sym_5336⁻¹, mul_assoc _ aux_sym_5555, (aux_eq_lem_10691 δ a2).2.1, mul_one, aux_decl_336 (aux_eq_lem_10691 δ a1).2.2, mul_assoc m⁻¹, aux_decl_336 aux_sym_9946, mul_assoc _ m,
      aux_sym_9946, mul_one] at this
  obtain ⟨c1, aux_sym_8407, c2, aux_sym_6691, rfl⟩ := hb
  have t2 : ∀ i, -1 ≤ H.wt i ⬝ᵥ μ' := fun i => by
    have := aux_iff_lem_981.1 (aux_decl_588 (A := O.toSubring) δ aux_sym_8753 u1 (mul_mem (aux_sym_5971 le_top a1) aux_sym_1112) k (mul_mem m1 (aux_sym_5971 le_top a2)) ϖ.1 (by
      convert mul_mem (mul_mem (mul_mem (le a1) (aux_mem_lem_800 γ (mul_mem aux_sym_2778 aux_sym_8407))) (show ϖ.1 • H.aux_sym_9569 μ ϖ ∈ _ from aux_iff_lem_981.2 fun i j => by
        rw [AuxNs4060.aux_sym_9569, Matrix.smul_apply, diagonal_apply]
        split_ifs
        · rw [smul_eq_mul, ← Units.val_mul, ← _root_.zpow_one_add]
          exact (φ.pow _).2 (by have := abs_le.1 (c i); omega)
        · simp)) (mul_mem (aux_mem_lem_800 γ (mul_mem aux_sym_6691 y2)) (le a2)) using 1
      have e' : ∀ M, g * (u * (m * M)) = y⁻¹ * M := fun M => by
        rw [← aux_decl_336 g2 (y⁻¹ * M), e, mul_assoc, mul_assoc, aux_decl_336 h_step_28263]
      simp only [mul_assoc, e', mul_smul_comm, smul_mul_assoc]
      simp only [e, mul_assoc, aux_decl_336 (mul_eq_one_comm.1 aux_sym_10939), aux_decl_336 aux_sym_3185])) i i
    rw [mul_assoc aux_sym_5336, ← mul_assoc _ m, mul_assoc aux_sym_5336, ← f, AuxNs4060.aux_sym_9569, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul,
      ← Units.val_mul, ← _root_.zpow_one_add, φ.pow] at this
    omega
  have aux_sym_9222 : ∀ i, |H.wt i ⬝ᵥ μ'| ≤ 1 := fun i => abs_le.2 ⟨t2 i, by
    obtain ⟨j, e⟩ := aux_sym_2786 γ.d.aux_sym_8325 i
    have := t2 j
    rw [aux_eq_lem_16109 e] at this
    omega⟩
  obtain ⟨ω, aux_sym_9003, aux_sym_6212⟩ := aux_eq_lem_13360 (Λ' := Λ) γ.d.aux_sym_8325 one_pos (aux_mem_lem_2359 φ γ (t1.mono fun _ a => a.1)
    (AuxStruct224.aux_sym_4629 φ δ h g2 (((AuxStruct224.G aux_sym_8407).aux_lem_2609 (.aux_sym_9569 μ)).aux_lem_12219 (.G aux_sym_6691)))) (fun i a => ⟨aux_sym_9222 i, fun _ => a⟩) (fun i _ => c i) (by simp)
  obtain ⟨s, s1, w, s2, aux_sym_7098⟩ := aux_eq_lem_12810 γ.x aux_sym_9003
  exact ⟨μ', t1, aux_sym_9222, s, s1, w, s2, fun v => by rw [aux_sym_7098, aux_sym_6212]⟩
variable (τ : K →+* K) (i : ∀ a ∈ O.toSubring, τ a ∈ O.toSubring)
include i
theorem aux_sym_7062 (f : Units.map τ ϖ = ϖ) (h : g ∈ G H Λ ⊤) (k : g⁻¹ * g.map τ ∈ G H (aux_sym_1389 Λ η) ⊤) :
    AuxStruct224 H (aux_sym_1389 Λ η) O.toSubring ϖ (g⁻¹ * g.map τ) 0 := by
  have δ := (γ.map O.toSubring.subtype).d.toAuxStruct77
  obtain ⟨g1, g2, aux_sym_8244⟩ := aux_eq_lem_10691 δ h
  obtain ⟨u, u1, m, m1, y, aux_sym_2778, e⟩ := aux_eq_lem_11744 γ η g1
  obtain ⟨u', aux_sym_8753, aux_sym_10939⟩ := aux_lem_11867 δ u1
  obtain ⟨aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ := aux_eq_lem_10691 δ m1
  obtain ⟨y2, h_step_28263, -⟩ := aux_eq_lem_10691 δ aux_sym_2778
  have aux_sym_8362 := mem_of_ring_hom_subring_lem τ δ.two (A' := ⊤) (fun _ _ => trivial) m1
  obtain ⟨q, hq⟩ := AuxStruct224.ex φ m1
  have := (hq.aux_lem_12219 (.G (γ.d.int (mul_mem (mul_mem aux_sym_1112 k) aux_sym_8362) (aux_iff_lem_981 (A := O.toSubring).1 (by
    have := aux_decl_588 (A := O.toSubring) δ aux_sym_8753 (mem_of_ring_hom_lem_22 τ δ.two u1) aux_sym_1112 k aux_sym_8362 1 (by
      convert mul_mem (aux_mem_lem_800 γ aux_sym_2778) (aux_mem_lem_800 γ (mem_of_ring_hom_subring_lem τ δ.two i y2)) using 1
      rw [one_smul, ← aux_decl_336 g2 y⁻¹, e]
      simp only [mul_assoc, h_step_28263, mul_one, Matrix.map_mul, aux_decl_336 (mul_eq_one_comm.1 aux_sym_10939), aux_decl_336 aux_sym_3185])
    rwa [one_smul] at this))))).mul ((f ▸ hq.map τ δ.two i).aux_decl_130 δ (aux_eq_lem_13814 τ aux_sym_9946))
  rwa [add_neg_cancel, mul_assoc, mul_assoc, aux_eq_lem_13814 τ aux_sym_9946, mul_one, aux_decl_336 aux_sym_9946] at this
theorem aux_sym_36 {u : Kˣ} (a : u ∈ O.toSubring.toSubmonoid.units) (f : Units.map τ ϖ = u * ϖ) (e : g * g' = 1) (c : b.map τ = b)
    (h : g' * g.map τ ∈ G H Λ O.toSubring) (m : aux_sym_87 H w (g' * g.map τ)) (ht : t ∈ T H O.toSubring)
    (d : g' * b * g = t * H.aux_sym_9569 η ϖ) (v) : w v ⬝ᵥ η = v ⬝ᵥ η := by
  have δ := (γ.map O.toSubring.subtype).d.toAuxStruct77
  obtain ⟨η', d'⟩ := aux_decl_343 w η
  obtain ⟨t', t1, t2⟩ := aux_sym_10.aux_lem_10361 ht
  obtain ⟨h1, h2, -⟩ := aux_eq_lem_10691 δ h
  have k := congrArg (fun M => t' * (g' * g.map τ * M.map τ * H.aux_sym_9569 (-η) ϖ)) d
  simp only [Matrix.map_mul, c] at k
  rw [show (H.aux_sym_9569 η ϖ).map τ = _ from aux_sym_10593 τ η ϖ, f, ← aux_sym_611, mul_assoc (g'.map τ), mul_assoc g', aux_decl_336 (aux_eq_lem_13814 τ e), ← aux_decl_336 e (g.map τ),
    ← mul_assoc b, ← mul_assoc g', ← mul_assoc g', d, aux_decl_336 e, mul_assoc, m.aux_sym_9569 (μ := -η') fun v => by
      rw [dotProduct_neg, dotProduct_neg, d'], mul_assoc t, aux_decl_336 (mul_eq_one_comm.1 t2), ← mul_assoc, aux_lem_19528] at k
  simp only [mul_assoc, aux_eq_lem_1721, mul_one] at k
  have := aux_lem_15979 φ γ.d.aux_sym_8325 (q := η + -η') fun j => by
    have := aux_sym_10.aux_mem_lem_2079 γ.d.two (mul_mem (mul_mem (aux_sym_10.aux_lem_7219 t1) (mul_mem h (aux_sym_10.aux_lem_7219 (mul_mem (mem_of_subring_lem_20 τ i ht) (aux_mem_lem_1549 η a.1 a.2))))) h1) j j
    rwa [mul_assoc g', ← k, mul_assoc, h2, mul_one, AuxNs4060.aux_sym_9569, diagonal_apply_eq] at this
  rw [← d' v, add_neg_eq_zero.1 this]
end
end aux_sym_6671.aux_sym_5566.AuxNs3190
