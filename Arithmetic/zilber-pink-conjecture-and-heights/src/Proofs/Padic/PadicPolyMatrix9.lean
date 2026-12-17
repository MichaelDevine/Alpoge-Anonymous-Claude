import Proofs.Matrix.MatrixDetLe2
import Proofs.Matrix.MatrixRingHomSubring4
import Proofs.General.AuxLemmas1593
import Proofs.Polynomial.PolyMatrixIdealEq2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_4729.aux_sym_5566 (aux_sym_10849 aux_sym_6157 Sc aux_lem_19178 aux_le_lem_8838 aux_le_lem_8572 aux_le_lem_7984 aux_le_lem_9093 aux_eq_lem_13728 mem_of_subring_lem_11)
open aux_sym_7836 (AuxNs4060)
theorem _root_.aux_sym_4729.aux_sym_5566.aux_sym_3790 : aux_sym_10849 (aux_sym_6157 · 3) auxDef_6783 rfl := fun n l H σ R₀ hR sz => ⟨_, aux_sym_4729.aux_sym_5566.aux_le_lem_104 σ sz (aux_sym_4729.aux_sym_5566.aux_le_lem_8616 hR), Nat.succ_pos _, fun Λ R _ A ok ν s nd hs g hg => by
  have γ := σ.aux_sym_1573 le_rfl ok.aux_sym_303
  have γ' := σ.aux_sym_1573 le_rfl ok.unit'
  have hS : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
  obtain ⟨g, h0, rfl⟩ := (subring_eq_lem_3 A γ.two _).ge hg
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.aux_sym_110 hS nd hs ((γ.aux_eq_lem_9305 hS).ge h0)
  have e : A.subtype.mapMatrix (F H s a) = F H s fun i => (a i : R) := by
    rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => aux_sym_1708 _ γ.two i _)
  have a2 : ∀ i, i ∉ s → (a i : R) = 0 := fun i b => congrArg Subtype.val (a1 i b)
  exact ⟨_, ⟨fun i => (a i).2, a2, e⟩, fun b hb => (γ'.aux_sym_110 hS nd hs (γ'.aux_eq_lem_978 hS (fun i => (hs i).1) _).1).unique
    ⟨hb.2.1, e.symm.trans hb.2.2⟩ ⟨a2, rfl⟩⟩⟩
theorem _root_.aux_sym_4729.aux_sym_5566.rel : aux_sym_10849 (aux_sym_6157 · 3) auxDef_3761 rfl := fun n l H σ R₀ hR sz => by
  have hT := aux_lem_19178 hR sz
  obtain ⟨c, _, c0, c1, c2⟩ := aux_le_lem_8838 σ sz hT.1
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ R _ A ok => ?_⟩
  have γ := c2 c le_rfl _ ok.aux_sym_303
  have γ' := c2 c le_rfl _ ok.unit'
  refine ⟨aux_sym_8422 γ'.two, fun g h => ⟨γ'.aux_lem_22736 h, aux_mem_lem_2079 γ.two h, (γ'.aux_lem_3476 h).imp fun _ a => ⟨a.1, a.2.1⟩⟩, fun i hi =>
    ⟨γ'.aux_sym_9418 hi, (σ.aux_sym_2786 i).imp fun _ a => a.1, fun ν u a => aux_eq_lem_6558 ν u i a, fun j hj => ⟨fun e a ha b hb => ?_, fun e => ?_⟩⟩⟩
  · obtain ⟨y, h1, h2⟩ := γ.aux_lem_290 hi hj e ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨_, (subring_eq_lem_3 A γ.two _).le ⟨y, h1, rfl⟩, ?_⟩
    have := congrArg A.subtype.mapMatrix h2
    simp only [map_mul, aux_sym_1708 _ γ.two] at this
    exact this
  · obtain ⟨m, ν, d⟩ := σ.aux_sym_3150 hi e
    exact ⟨m, ν, Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 d.ne) (c1 d))), d.two,
      d.aux_sym_62 γ'.toAuxStruct77 (γ'.aux_sym_3150 d)⟩
theorem _root_.aux_sym_4729.aux_sym_5566.aux_sym_43 : aux_sym_10849 (aux_sym_6157 · 4) aux_sym_3096 rfl := fun n l H σ R₀ hR sz => by
  have hT := aux_lem_19178 hR sz
  obtain ⟨c, _, c0, -, c2⟩ := aux_le_lem_8838 σ sz hT.1
  obtain ⟨V, v0, hV⟩ := σ.aux_decl_511
  have aux_sym_10146 := Nat.le_mul_of_pos_right c (Int.natAbs_pos.2 v0)
  refine ⟨_, aux_sym_4729.aux_sym_5566.det_le_of_matrix_lem_10 σ sz hT.1 ‹_› hV, c0.trans_le aux_sym_10146, fun _ R _ A ok => ?_⟩
  have γ := c2 _ aux_sym_10146 _ ok.aux_sym_303
  have γ' := c2 _ aux_sym_10146 _ ok.unit'
  refine ⟨fun g hg => aux_lem_28196 (p := fun g => ∃ t ∈ T H A, ∃ e ∈ U H A Set.univ, g = t * e) ⟨1, one_mem _, 1, one_mem _, by simp⟩
    ?_ ?_ ((aux_sym_8422 γ'.two).le hg), fun t ht => ?_⟩
  · rintro t ht _ - ⟨t', a, e, b, rfl⟩
    exact ⟨_, mul_mem ht a, e, b, (mul_assoc _ _ _).symm⟩
  · rintro i hi - a ha _ - ⟨t, b, e, d, rfl⟩
    obtain ⟨t', t1, t2, aux_sym_9222⟩ := aux_lem_10361 b
    refine ⟨t, b, _, mul_mem (aux_mem_lem_1901 (Ψ := Set.univ) hi trivial (mul_mem (aux_mem_lem_2079 γ.two (aux_lem_7219 (Λ := ⊤) t1) i i) ha)) d, ?_⟩
    rw [← one_mul (x H i a), ← t2, mul_assoc t, aux_eq_lem_1260 t1, mul_assoc, mul_assoc, ← mul_assoc t', aux_sym_9222, one_mul]
  obtain ⟨t, h, rfl⟩ := (subring_eq_lem A).ge ht
  refine (subring_eq_lem_3 A γ.two _).le ⟨_, ?_, map_pow _ t _⟩
  clear ht
  induction h using Submonoid.closure_induction with
  | one => rw [one_pow]; exact one_mem _
  | mul a b ha hb h1 h2 =>
    obtain ⟨a, rfl⟩ := aux_eq_lem_6182 ha
    obtain ⟨b, rfl⟩ := aux_eq_lem_6182 hb
    rw [(commute_diagonal a b).mul_pow]; exact mul_mem h1 h2
  | mem t h =>
    obtain ⟨ν, u, -, -, rfl⟩ := h
    obtain ⟨e, he⟩ : V.det ∣ (V.det.natAbs : ℤ) := Int.dvd_natAbs.2 dvd_rfl
    rw [aux_lem_31648, pow_mul, ← zpow_natCast, he, mul_comm, _root_.zpow_mul, ← aux_eq_lem_11501, ← vecMul_one ν, ← vecMul_smul, ← adjugate_mul,
      ← vecMul_vecMul, vecMul_eq_sum]
    generalize (u ^ c) ^ e = z
    refine Finset.sum_induction _ (fun ν => H.aux_sym_9569 ν z ∈ U H ⊤ Set.univ) (fun a b c d => by rw [← aux_lem_19528]; exact mul_mem c d)
      (by simp [AuxNs4060.aux_sym_9569]) fun k _ => ?_
    obtain ⟨i, j, m, -, d⟩ := hV k
    rw [aux_eq_lem_11501]; exact γ.aux_mem_lem_789 (Ψ := Set.univ) d trivial trivial _
end aux_sym_6671.aux_sym_5566
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_4729.aux_sym_5566 (aux_sym_10849 aux_sym_6157 Sc aux_lem_19178 aux_le_lem_8838 aux_le_lem_8572 aux_le_lem_7984 aux_le_lem_9093 aux_eq_lem_13728 mem_of_subring_lem_11)
open aux_sym_7836 (AuxNs4060)
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
theorem _root_.aux_sym_4729.aux_sym_5566.aux_sym_7269 : aux_sym_10849 (aux_sym_6157 · 3) auxDef_10264 rfl := fun n l H σ R₀ hR sz => by
  have hT := aux_lem_19178 hR sz
  obtain ⟨c, _, c0, c1⟩ := aux_le_lem_8572 σ sz hT.1
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ R _ ok ν g h => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  exact ⟨⟨γ.aux_sym_7269 h.2 h.1.exists_right_inv.choose_spec (fun _ _ a => (a trivial).elim) fun _ _ a => (a trivial).elim,
    fun ⟨u, a, u', b, m, c, d, e⟩ => d ▸ γ.aux_sym_8585 a b c.1 e⟩, fun _ => γ.aux_lem_17084 δ⟩
theorem _root_.aux_sym_4729.aux_sym_5566.aux_decl_416 : aux_sym_10849 (aux_sym_6157 · 7) auxDef_11238 rfl := fun n l H σ R₀ hR sz => by
  have hT := aux_lem_19178 hR sz
  obtain ⟨c1, _, c0, h1⟩ := aux_le_lem_8572 σ sz hT.1
  obtain ⟨c2, _, h2⟩ := aux_le_lem_9093 σ sz hT.1
  have := σ.aux_lem_33495.to_subtype
  choose D D' hD using fun w : {w | auxDef_12314 H w} => aux_eq_lem_13728 σ sz hT.1 w.2
  obtain ⟨c, e0, e1, e2, aux_sym_7858⟩ : ∃ c, c ≤ aux_sym_6157 R₀ 7 ∧ c1 ≤ c ∧ c2 ≤ c ∧ aux_sym_6157 R₀ 6 ≤ c :=
    ⟨aux_sym_6157 R₀ 6, by omega, by omega, by omega, le_rfl⟩
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun _ => ⟨((Set.toFinite {w : {w | auxDef_12314 H w} | ∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧
    ∃ g g' : aux_sym_5046 n k, aux_sym_9970 H w.1 g g'}).image fun w => D w c aux_sym_7858).toFinset, ?_, fun R _ _ ok g => ?_⟩⟩
  · simp only [Set.Finite.mem_toFinset]
    rintro _ ⟨w, a, rfl⟩ i j f
    have z : (c.factorial : ℚ) ≠ 0 := by exact_mod_cast c.factorial_ne_zero
    rw [← w.2.2.2 (H.wt j), not_not.1 (mt ((hD w c aux_sym_7858 a ℚ _ (mul_inv_cancel₀ z)).mon i j) (by simpa [aux_sym_43, z] using f))]
  simp only [Set.Finite.mem_toFinset]
  obtain ⟨γ, δ⟩ := h1 c e1 R ok.unit'
  obtain ⟨r, hr⟩ := ok.unit'.exists_right_inv
  have q : ∀ (d : aux_sym_5046 n ℤ) k, (c.factorial : R) • g = d.map (Int.cast : ℤ → R) * k ↔ g = aux_sym_43 r d * k := fun d k => by
    rw [aux_sym_43, smul_mul_assoc]
    exact ⟨fun e => by rw [← e, smul_smul, mul_comm, hr, one_smul], fun e => by rw [e, smul_smul, hr, one_smul]⟩
  simp only [q, aux_sym_8422 γ.two]
  refine ⟨fun h => ?_, ?_⟩
  swap
  · rintro ⟨_, ⟨⟨w, a, rfl⟩, k, b, rfl⟩, -⟩
    have s := hD w c aux_sym_7858 a R r hr
    exact ⟨(IsUnit.of_mul_eq_one _ s.inv).mul (γ.aux_lem_22736 b).1, s.hm.mul (γ.aux_lem_22736 b).2⟩
  let φ := IsLocalRing.residue R
  have u : IsUnit (c.factorial : IsLocalRing.ResidueField R) := map_natCast φ _ ▸ ok.unit'.map φ
  obtain ⟨g', e⟩ := h.1.exists_right_inv
  obtain ⟨w, aux_sym_3055, s, s', s1, s2⟩ := (γ.map φ).aux_decl_795 (δ.map φ) (h2 c e2 _ u) (of_ring_hom_lem_175 φ h.2) (by rw [← map_mul, e, map_one])
  have t := hD ⟨w, aux_sym_3055⟩ c aux_sym_7858 ⟨_, _, u, _, _, s1⟩ R r hr
  have aux_sym_5336 := γ.lift (Λ := ⊤) δ φ IsLocalRing.residue_surjective ((t.hm.aux_decl_130 t.inv).mul h.2) (aux_sym_10.aux_eq_lem_16063 (mul_eq_one_comm.1 t.inv) e)
    (fun _ _ a => (a trivial).elim) (fun _ _ a => (a trivial).elim) (by rwa [map_mul, ← (aux_sym_9970.aux_lem_361 (δ.map φ) aux_sym_3055.1 s1 (t.map φ)).2])
  refine ⟨_, ⟨⟨⟨w, aux_sym_3055⟩, ⟨_, _, u, _, _, s1⟩, rfl⟩, _, aux_sym_5336, by rw [← mul_assoc, t.inv, one_mul]⟩, ?_⟩
  rintro _ ⟨⟨⟨v, v1⟩, a, rfl⟩, k, b, rfl⟩
  obtain ⟨k', aux_sym_8407, aux_sym_6691, -⟩ := γ.aux_lem_3476 b
  have aux_sym_5555 := mul_mem aux_sym_5336 aux_sym_8407
  rw [mul_assoc, mul_assoc, aux_sym_6691, mul_one] at aux_sym_5555
  have aux_sym_3657 := (γ.map φ).aux_mem_lem_1045 (δ.map φ) (aux_sym_6413 φ γ.two aux_sym_5555) (of_ring_hom_lem_12 φ ((t.mon.aux_decl_130 t.inv).mul (hD _ c aux_sym_7858 a R r hr).mon))
  obtain rfl : v = w := AddEquiv.ext fun y => w.symm_apply_eq.1 (LinearMap.congr_fun (σ.aux_eq_lem_7919 (aux_sym_10.aux_sym_6287 σ) aux_sym_3657 fun z p =>
    ⟨(σ.aux_mem_lem_99 aux_sym_3657).1 z p.1, trivial, p.2.2.trans_eq ((v1.2.2 z).symm.trans ((congrArg (· ⬝ᵥ 1) (w.apply_symm_apply _)).symm.trans (aux_sym_3055.2.2 _)))⟩) y)
  rfl
end aux_sym_6671.aux_sym_5566
namespace aux_sym_6671.aux_sym_5566.aux_sym_10
open Matrix aux_sym_6671.L
open aux_sym_4729.aux_sym_5566 (aux_sym_10849 aux_sym_6157 Sc aux_lem_19178 aux_le_lem_8838 aux_le_lem_8572 aux_le_lem_7984 aux_le_lem_9093 aux_eq_lem_13728 mem_of_subring_lem_11)
open aux_sym_7836 (AuxNs4060)
theorem _root_.aux_sym_4729.aux_sym_5566.aux_sym_10505 : aux_sym_10849 (aux_sym_6157 · 4) subringFinsetCardDef rfl := fun n l H σ R₀ hR sz => by
  have hT := aux_lem_19178 hR sz
  classical
  obtain ⟨c, _, hc⟩ := aux_le_lem_7984 σ sz hT.1
  refine ⟨c + n ^ n + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ k _ ok => ?_⟩
  have γ := hc _ (by omega) k ok.unit'
  refine ⟨fun g hg => ?_, fun w a w' b u p u' q e => ?_, ?_⟩
  · obtain ⟨u, a, s, b, r⟩ := γ.aux_sym_10505 (aux_sym_6287 σ) (aux_sym_6287 σ) hg
    exact ⟨u, a, s, aux_sym_3053.N γ.toAuxStruct77 b, r⟩
  · obtain ⟨a1, _, a2, -⟩ := γ.aux_mem_lem_177 a
    obtain ⟨aux_sym_8407, _, aux_sym_6691, -⟩ := γ.aux_mem_lem_177 b
    exact γ.aux_sym_1626 (aux_lem_5962 γ.toAuxStruct77 a1) (by simpa only [map_zero] using a2.aux_sym_1814 0) aux_sym_8407 aux_sym_6691 p q e
  · obtain ⟨r, r1, r2⟩ := γ.aux_lem_184 (Λ := Λ) (hc _ (by omega) _ ok.aux_sym_303).two
    refine ⟨Finset.univ.image r, Finset.card_image_le.trans (by simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; omega),
      fun g hg => ?_, fun g hg => ?_⟩
    · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hg
      exact aux_sym_3053.N γ.toAuxStruct77 (r1 f)
    · obtain ⟨f, t⟩ := r2 g (γ.aux_mem_lem_177 hg)
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ f), t⟩
theorem _root_.aux_sym_4729.aux_sym_5566.aux_sym_5282 : aux_sym_10849 (aux_sym_6157 · 4) subringDef_31 rfl := fun n l H σ R₀ hR sz => by
  have hT := aux_lem_19178 hR sz
  obtain ⟨c, _, hc⟩ := aux_le_lem_7984 σ sz hT.1
  refine ⟨c + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ok g hg => ?_⟩
  have γ' := hc _ (by omega) _ ok.aux_sym_303
  exact ⟨γ'.int hg, γ'.aux_sym_5282 (aux_sym_6287 σ) hg⟩
theorem _root_.aux_sym_4729.aux_sym_5566.aux_sym_386 : aux_sym_10849 (aux_sym_6157 · 4) aux_sym_8344 rfl := fun n l H σ R₀ hR sz => by
  have hT := aux_lem_19178 hR sz
  obtain ⟨c, _, hc⟩ := aux_le_lem_7984 σ sz hT.1
  obtain ⟨c1, _, h1⟩ : ∃ c1 ≤ n, ∀ a, (H.wt a ⬝ᵥ 1).natAbs ≤ c1 := ⟨n, le_rfl, fun a => (aux_sym_4729.aux_sym_5566.aux_sym_2116 σ a).1.le⟩
  refine ⟨c + c1 + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ok d hd η hη h g hg k hk f => ?_⟩
  have γ' := hc _ (by omega) _ ok.aux_sym_303
  have γ := (γ'.map O.toSubring.subtype).toAuxStruct77
  by_cases d0 : d = 0
  · exact ⟨1, one_mem _, fun i j => by simp [d0]⟩
  obtain ⟨δ, rfl⟩ := isUnit_iff_ne_zero.2 d0
  obtain ⟨u, a1, t, a2, aux_sym_5336, a3, rfl⟩ := γ'.aux_sym_5282 (aux_sym_6287 σ) hg
  obtain ⟨t', aux_sym_8407, aux_sym_6691⟩ := aux_lem_10361 a2
  obtain ⟨u1, aux_sym_5404, aux_sym_9087⟩ := aux_eq_lem_13333 aux_sym_8407 a1
  obtain ⟨v, aux_sym_7089, aux_sym_4226⟩ := aux_lem_11867 γ aux_sym_5404
  obtain ⟨k', aux_sym_3940, h_step_40029⟩ := aux_lem_3476 γ a3
  obtain ⟨aux_sym_8753, c2, aux_sym_10146⟩ := aux_eq_lem_13333 hη aux_sym_5404
  have e1 : t' * (u * t * aux_sym_5336) = u1 * aux_sym_5336 := by rw [← mul_assoc, ← mul_assoc, aux_sym_9087, mul_assoc u1, mul_eq_one_comm.1 aux_sym_6691, mul_one]
  have e2 : v * aux_sym_8753 * η = aux_sym_5336 * k * k' := by
    rw [mul_assoc, ← aux_sym_10146, ← mul_one u1, ← h_step_40029, ← mul_assoc u1, ← e1, ← mul_assoc η, ← mul_assoc η, aux_eq_lem_8977 hη aux_sym_8407, mul_assoc t', f,
      ← mul_assoc t', e1, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 aux_sym_4226, one_mul]
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_lem_11867 γ (γ'.aux_mem_lem_2482 (mul_mem aux_sym_7089 c2) hη (e2 ▸ aux_mem_lem_2079 γ'.two (mul_mem (mul_mem a3 hk) aux_sym_3940))).1
  obtain ⟨e, -, rfl⟩ := aux_sym_5469.1 hη
  have p1 := γ'.aux_sym_2562 hd h aux_sym_7089 aux_sym_7014 (by
    rw [← mul_one (z * v * _), ← aux_sym_4226, ← mul_assoc, mul_assoc _ _ u1, aux_sym_10146, ← mul_assoc, mul_assoc z, mul_eq_one_comm.1 aux_sym_619, one_mul])
  obtain ⟨v', p2, aux_sym_838⟩ := aux_lem_11867 γ p1
  have pi := aux_eq_lem_1721 (H := H) 1 δ
  have aux_sym_7858 : H.aux_sym_9569 1 δ * t' * (u * t * aux_sym_5336) = v' * H.aux_sym_9569 1 δ * aux_sym_5336 := by
    rw [mul_assoc, e1, ← mul_assoc, ← one_mul (H.aux_sym_9569 1 δ * u1), ← mul_eq_one_comm.1 aux_sym_838, mul_assoc v', mul_assoc _ (H.aux_sym_9569 (-1) δ),
      ← mul_assoc (H.aux_sym_9569 (-1) δ), mul_eq_one_comm.1 pi, one_mul, mul_assoc _ v, mul_eq_one_comm.1 aux_sym_4226, mul_one]
  have q : ∀ {A B : aux_sym_5046 n K} (ν), (∀ a, (H.wt a ⬝ᵥ ν).natAbs ≤ c1) → A ∈ G H Λ O.toSubring → B ∈ G H Λ O.toSubring → ∀ i j,
      δ.1 ^ (c + c1 + 1) * (A * H.aux_sym_9569 ν δ * B) i j ∈ O := fun ν r a b i j => by
    have := aux_lem_5108 (aux_lem_5108 (aux_mem_lem_2079 γ'.two a) (g' := δ.1 ^ (c + c1 + 1) • H.aux_sym_9569 ν δ) fun s t => by
      rw [Matrix.smul_apply, AuxNs4060.aux_sym_9569, diagonal_apply, smul_eq_mul]
      split_ifs
      · rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← _root_.zpow_natCast, ← _root_.zpow_add]
        exact aux_mem_lem_2558 hd (by have := r s; omega)
      · rw [mul_zero]; exact zero_mem _) (aux_mem_lem_2079 γ'.two b) i j
    rwa [mul_smul_comm, smul_mul_assoc] at this
  refine ⟨_, mul_mem (subring_mem_lem_12 1 δ) aux_sym_8407, fun i j => ?_⟩
  rw [aux_sym_7858, inv_eq_right_inv (aux_eq_lem_16063 (aux_eq_lem_16063 (mul_eq_one_comm.1 aux_sym_838) pi) h_step_40029), ← mul_assoc k']
  exact ⟨q 1 h1 (aux_lem_27901 p2) a3 i j, q (-1) (fun a => by rw [dotProduct_neg, Int.natAbs_neg]; exact h1 a) aux_sym_3940 (aux_lem_27901 p1) i j⟩
end aux_sym_6671.aux_sym_5566.aux_sym_10
namespace aux_sym_6671.aux_sym_5566.aux_sym_10
open Matrix aux_sym_6671.L
open aux_sym_4729.aux_sym_5566 (aux_sym_10849 aux_sym_6157 Sc aux_lem_19178 aux_le_lem_8838 aux_le_lem_8572 aux_le_lem_7984 aux_le_lem_9093 aux_eq_lem_13728 mem_of_subring_lem_11)
open aux_sym_7836 (AuxNs4060)
open IsLocalRing
theorem _root_.aux_sym_4729.aux_sym_5566.local_ring_le_lem {n l : ℕ} {H : AuxNs4060 n l} (σ : Std H) {R₀ : ℕ} (hR : aux_sym_4729.aux_sym_6058 R₀) (sz : Sc R₀ H.L) : ∃ c₀ ≤ 2 * aux_sym_6157 R₀ 3, ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R] [IsLocalRing R],
    IsUnit (c.factorial : R) → AuxNs1249 H R ∧ ∀ Λ, subringDef_10 H R Λ := by
  obtain ⟨c1, _, h1⟩ := aux_le_lem_7984 σ sz (aux_sym_4729.aux_sym_5566.aux_le_lem_8616 hR)
  obtain ⟨c2, _ : c2 ≤ aux_sym_6157 R₀ 3, -, h2⟩ := aux_sym_4729.aux_sym_5566.aux_sym_7269 n l H σ R₀ hR sz
  refine ⟨c1 + c2, by omega, fun c hc R _ _ u => ?_⟩
  have γ := h1 c (by omega) R u
  refine ⟨γ, fun Λ ν g hg => (h2 Λ R (subring_lem (aux_lem_14268 (by omega) u)) ν g ⟨?_, aux_lem_5962 γ.toAuxStruct77 hg⟩).2 inferInstance hg⟩
  obtain ⟨g', -, e⟩ := aux_lem_3476 γ.toAuxStruct77 hg
  exact ⟨⟨g, g', e, mul_eq_one_comm.1 e⟩, rfl⟩
open aux_sym_4729.aux_sym_5566 (local_ring_le_lem)
theorem _root_.aux_sym_4729.aux_sym_5566.aux_sym_1814 : aux_sym_10849 (aux_sym_6157 · 4) auxDef_11512 rfl := fun n l H σ R₀ hR sz => by
  have hT := aux_lem_19178 hR sz
  obtain ⟨c, _, hc⟩ := local_ring_le_lem σ hR sz
  refine ⟨c + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ d ok g hg => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.aux_sym_303
  have γ := (γ'.map O.toSubring.subtype).toAuxStruct77
  obtain ⟨ν, p, k, q, r⟩ := γ'.aux_lem_23323 (aux_sym_1959 d) hg
  obtain ⟨k', q', e⟩ := aux_lem_3476 γ q
  refine ⟨ν, ⟨p, k', q', ?_⟩, fun μ ⟨p', aux_sym_5336, aux_sym_1323, r1⟩ => γ'.eq_of_local_ring_lem_8 (aux_sym_1959 d) (b Λ) p p' (mul_mem q aux_sym_1323) (r.trans (mul_assoc k aux_sym_5336 _ ▸ aux_sym_491.mul r1 k))⟩
  have := (r.symm γ).mul k'
  rwa [← mul_assoc, mul_eq_one_comm.1 e, one_mul] at this
theorem _root_.aux_sym_4729.aux_sym_5566.aux_sym_2755 : aux_sym_10849 (aux_sym_6157 · 4) finsetCardDef_69 rfl := fun n l H σ R₀ hR sz => by
  have hT := aux_lem_19178 hR sz
  classical
  obtain ⟨c, _, hc⟩ := local_ring_le_lem σ hR sz
  refine ⟨c + n ^ n * n + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ q d ok q0 hq ν t ht => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.aux_sym_303
  have γ := (γ'.map O.toSubring.subtype).toAuxStruct77
  obtain ⟨ρ, τ⟩ := aux_decl_349 O.toSubring
  obtain ⟨s, nd, -, hs⟩ := aux_sym_6499 (H := H) (aux_sym_326 Λ ν 0)
  obtain ⟨r, r1, r2⟩ := γ'.aux_lem_184 (Λ := Λ) (A := ⊤) (γ'.map (Subring.topEquiv (R := O.toSubring)).symm.toRingHom).two
  obtain ⟨e, e1, e2, aux_sym_3644⟩ : ∃ e : Fin n → ℕ, (∀ i ∈ s, (e i : ℤ) = H.wt i ⬝ᵥ ν) ∧ (∀ i, i ∉ s → e i = 0) ∧
      ∑ i ∈ t, (H.wt i ⬝ᵥ ν).toNat = ∑ i, e i := by
    refine ⟨fun i => if i ∈ t then (H.wt i ⬝ᵥ ν).toNat else 0, fun i p => ?_, fun i p => ?_, by rw [Finset.sum_ite_mem, Finset.univ_inter]⟩
    · obtain ⟨p, p'⟩ := (hs i).1 p
      simp only [if_pos ((ht i).2 p)]; omega
    · have : H.wt i ∈ Λ → ¬(0 : ℤ) < H.wt i ⬝ᵥ ν := fun a b => p ((hs i).2 ⟨a, b⟩)
      by_cases f : i ∈ t
      · have := this ((ht i).1 f)
        simp only [if_pos f]; omega
      · simp only [if_neg f]
  rw [aux_sym_3644]
  have aux_sym_3836 : ∀ {k : ℕ} {z : ℤ}, (k : ℤ) = z → (ϖ ^ z).1 = ϖ.1 ^ k := fun h => by rw [← h, _root_.zpow_natCast, Units.val_pow_eq_pow_val]
  let aux_sym_8115 : (Fin n → ℕ) → Type := fun e => ∀ i, aux_sym_8586 O ϖ ρ (e i)
  have aux_sym_519 : ∀ e, Nat.card (aux_sym_8115 e) = q ^ ∑ i, e i := fun e => by
    rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_congr rfl fun i _ => by rw [card_eq_lem_101 d τ, hq]
  haveI aux_sym_10569 : ∀ e, Finite (aux_sym_8115 e) := fun e => Nat.finite_of_card_ne_zero (by rw [aux_sym_519]; positivity)
  let cs : aux_sym_5046 n K → Set (aux_sym_5046 n K) := fun g => (g * ·) '' G H Λ O.toSubring
  let h_step_36782 : aux_sym_8115 e → Set (aux_sym_5046 n K) := fun ξ => cs (H.aux_sym_9569 ν ϖ * F H s fun i => (ξ i).1)
  let ψ : aux_sym_8115 e ⊕ (Σ p : (Fin n → Fin n) × {i // i ∈ s}, aux_sym_8115 (e - Pi.single p.2.1 1)) → Set (aux_sym_5046 n K) := Sum.elim h_step_36782 fun p =>
    cs (O.toSubring.subtype.mapMatrix (r p.1.1) * (H.aux_sym_9569 ν ϖ * F H s fun i => (p.2 i).1))
  generalize hS : {S : Set (aux_sym_5046 n K) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.aux_sym_9569 ν ϖ * ·) '' G H Λ O.toSubring} = 𝒮
  have sub : 𝒮 ⊆ ψ '' Set.univ := by
    rw [← hS]
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨M, p, rfl⟩ := aux_lem_1765 γ'.two hk
    obtain ⟨μ, u, hu, y, hy, f⟩ := γ'.aux_decl_164 r1 r2 ν p
    obtain ⟨a, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := γ'.aux_sym_16 (aux_sym_1959 d).mem (aux_sym_1959 d).aux_sym_344 (aux_sym_1959 d).aux_decl_448 (b Λ) τ nd hs hu hy
    have aux_sym_1912 : ∀ i, ϖ.1 ^ e i * a i ∈ O.toSubring := fun i => by
      by_cases z : i ∈ s
      · rw [← aux_sym_3836 (e1 i z)]; exact a3 i
      · rw [a1 i z, mul_zero]; exact zero_mem _
    rcases f with rfl | ⟨f, i, aux_sym_7635, aux_sym_4725, rfl⟩
    · exact ⟨.inl fun i => ⟨a i, a2 i, aux_sym_1912 i⟩, trivial, ((aux_lem_5686 γ).2 aux_sym_6135).symm⟩
    refine ⟨.inr ⟨(f, ⟨i, (hs i).2 aux_sym_7635⟩), fun j => ⟨a j, a2 j, ?_⟩⟩, trivial, ((aux_lem_5686 γ).2 ?_).symm⟩
    · show ϖ.1 ^ (e j - (Pi.single i 1 : Fin n → ℕ) j) * a j ∈ _
      by_cases z : j = i
      · rw [z, Pi.single_eq_same, ← aux_sym_3836 (z := -1 + H.wt i ⬝ᵥ ν) (by have := e1 i ((hs i).2 aux_sym_7635); have := aux_sym_7635.2; omega)]
        exact aux_sym_6438 i aux_sym_4725
      · rw [Pi.single_eq_of_ne z]; exact aux_sym_1912 j
    · rw [map_mul, mul_assoc]; exact aux_sym_6135.mul _
  have fin := (Set.finite_univ.image ψ).subset sub
  have z0 : ∀ (ξ : aux_sym_8115 e) i, i ∉ s → (ξ i).1 = 0 := fun ξ i p => aux_eq_zero_lem_1548 τ (e2 i p) _
  refine ⟨𝒮.ncard, fin.cast_ncard_eq.symm, ?_, ?_⟩
  · rw [← aux_sym_519, ← Set.ncard_univ]
    refine Set.ncard_le_ncard_of_injOn h_step_36782 (fun ξ _ => hS ▸ ⟨_, aux_mem_lem_742 (s := s) (a := fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * (ξ i).1) fun i p =>
      aux_mem_lem_2281 (aux_ne_zero_lem_181 ((hs i).1 p)) ((hs i).1 p).1 (by rw [aux_sym_3836 (e1 i p)]; exact (ξ i).2.2), congrArg cs (eq_of_list_lem_116 _ _ _ _)⟩) (fun ξ _ aux_sym_444 _ f => ?_) fin
    have := ((aux_lem_5686 γ).1 f).mul (H.aux_sym_9569 (-ν) ϖ)
    rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 (aux_eq_lem_1721 ν ϖ), one_mul, one_mul] at this
    exact funext fun i => Subtype.ext (congrFun (aux_eq_lem_13072 γ nd hs τ γ'.toAuxStruct77 (z0 aux_sym_444) (z0 ξ) (fun i => (aux_sym_444 i).2.1) (fun i => (ξ i).2.1) this) i)
  · have h1 := (Set.ncard_le_ncard sub (Set.finite_univ.image ψ)).trans (Set.ncard_image_le Set.finite_univ)
    rw [Set.ncard_univ, Nat.card_sum, Nat.card_sigma, aux_sym_519] at h1
    have h2 : ∀ p : (Fin n → Fin n) × {i // i ∈ s}, q * Nat.card (aux_sym_8115 (e - Pi.single p.2.1 1)) = q ^ ∑ i, e i := fun p => by
      rw [aux_sym_519, ← pow_succ']
      congr 1
      rw [show 1 = ∑ j, (Pi.single p.2.1 1 : Fin n → ℕ) j by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := e1 _ p.2.2
      have := ((hs _).1 p.2.2).2
      by_cases z : j = p.2.1
      · simp [z]; omega
      · simp [z]
    have h3 : Fintype.card ((Fin n → Fin n) × {i // i ∈ s}) ≤ n ^ n * n := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))
    refine (Nat.mul_le_mul_left q h1).trans ?_
    rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl fun p _ => h2 p, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
theorem _root_.aux_sym_4729.aux_sym_5566.aux_sym_4293 : aux_sym_10849 (aux_sym_6157 · 5) AuxNs539 rfl := fun n l H σ R₀ hR sz => by
  have hT := aux_lem_19178 hR sz
  obtain ⟨c, _ : c ≤ aux_sym_6157 R₀ 4, -, h⟩ := aux_sym_4729.aux_sym_5566.aux_sym_2755 n l H σ R₀ hR sz
  refine ⟨c + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ q d ⟨b, aux_sym_8407, aux_sym_6691⟩ q0 hq ν t ht => ?_⟩
  obtain ⟨m, p1, p2, aux_sym_838⟩ := h Λ K O ϖ q d ⟨b * (c + 1 : ℕ), mul_mem aux_sym_8407 (natCast_mem _ _), by
    rw [← aux_sym_6691, Nat.factorial_succ, Nat.cast_mul, mul_assoc]⟩ q0 hq ν t ht
  refine ⟨m, p1, p2, Nat.le_of_mul_le_mul_left (aux_sym_838.trans ?_) q0⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)
end aux_sym_6671.aux_sym_5566.aux_sym_10
namespace aux_sym_6671.aux_sym_5566.aux_sym_10
open Matrix aux_sym_6671.L
open aux_sym_4729.aux_sym_5566 (aux_sym_10849 aux_sym_6157 Sc aux_lem_19178 aux_le_lem_8838 aux_le_lem_8572 aux_le_lem_7984 aux_le_lem_9093 aux_eq_lem_13728 mem_of_subring_lem_11)
open aux_sym_7836 (AuxNs4060)
open aux_sym_4729.aux_sym_5566 (local_ring_le_lem)
theorem _root_.aux_sym_4729.aux_sym_5566.aux_sym_6037 : aux_sym_10849 (aux_sym_6157 · 4) listProdDef_5 rfl := fun n l H σ R₀ hR sz => by
  have hT := aux_lem_19178 hR sz
  obtain ⟨c, _, hc⟩ := local_ring_le_lem σ hR sz
  obtain ⟨N, _, hN⟩ : ∃ N, N = 3 * (n + 1) ^ n ∧ ∀ Λ (A : Type) [CommRing A] (B : Subring A), AuxNs1249 H B → ∀ g ∈ aux_sym_3053 H Λ B,
    aux_sym_7815 H B (aux_sym_9284 H B {i | H.wt i ∈ Λ}) N g := ⟨_, rfl, mem_of_subring_lem_11 σ⟩
  refine ⟨c + N + 5 * n + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ hϖ ok ν k hk h => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.aux_sym_303
  have γ := (γ'.map O.toSubring.subtype).toAuxStruct77
  have W : ∀ {Λ g}, g ∈ G H Λ O.toSubring → aux_sym_7815 H O.toSubring (aux_sym_9284 H O.toSubring {i | H.wt i ∈ Λ}) (n + N + (n + 0 + n)) g := fun {Λ g} hg => by
    obtain ⟨u, a1, s, a2, v, a3, t, aux_sym_6438, v', aux_sym_6135, rfl⟩ := γ'.aux_eq_lem_307 (b Λ) (aux_sym_6287 σ) (aux_sym_6287 σ) hg
    have p : ∀ {ν g}, g ∈ aux_sym_10408 H Λ O.toSubring ν → aux_sym_7815 H O.toSubring (aux_sym_9284 H O.toSubring {i | H.wt i ∈ Λ}) n g := fun h =>
      .aux_sym_10408 γ'.toAuxStruct77 h fun i p a q => ⟨aux_ne_zero_lem_181 p, p.1, q⟩
    exact ((p a1).mul aux_decl_244 (hN Λ K _ γ' s a2)).mul aux_decl_244 (((p a3).mul aux_decl_244 (.tor aux_sym_6438)).mul aux_decl_244 (p aux_sym_6135))
  let Q : Fin n → K → Prop := fun i a => H.wt i ≠ 0 ∧ H.wt i ∈ Λ ∧ a ∈ O.toSubring ∧ (ϖ ^ (-(H.wt i ⬝ᵥ ν))).1 * a ∈ O.toSubring
  show aux_sym_7815 H O.toSubring Q _ k
  by_cases z : ϖ⁻¹.1 ∈ O.toSubring
  · exact (W hk).mono (by omega) fun i a q => ⟨q.1, q.2.1, q.2.2,
      mul_mem (zpow_mem (show ϖ ∈ O.toSubring.toSubmonoid.units from ⟨hϖ, z⟩) _).1 q.2.2⟩
  have aux_sym_7848 : ∀ i a, ∀ r ∈ O.toSubring, Q i a → Q i (r * a) := fun i a r p q =>
    ⟨q.1, q.2.1, mul_mem p q.2.2.1, by rw [mul_left_comm]; exact mul_mem p q.2.2.2⟩
  obtain ⟨u, a1, m, a2, u', a3, rfl⟩ := γ'.aux_sym_187 (ν := -ν) (b Λ) hk fun s t f r r1 r2 => by
    have := mul_mem (aux_mem_lem_2079 γ'.two h s t) r1
    rw [AuxNs4060.aux_sym_9569, AuxNs4060.aux_sym_9569, mul_diagonal, diagonal_mul, mul_right_comm, mul_assoc _ _ r, r2, mul_one, ← Units.val_mul, ← _root_.zpow_add,
      aux_iff_lem_1909 hϖ z] at this
    rw [sub_dotProduct, dotProduct_neg (H.wt t)] at f
    omega
  have pi := aux_eq_lem_1721 (H := H) ν ϖ
  have aux_sym_5578 : ∀ v ∈ aux_sym_1389 Λ (-ν), v ⬝ᵥ ν = 0 := fun v p => neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (aux_iff_lem_1787.1 p).2)
  have lo : ∀ {i}, H.wt i ∈ aux_sym_326 Λ (-ν) 0 → H.wt i ⬝ᵥ ν ≤ 0 := fun p => by have := p.2; rw [dotProduct_neg] at this; omega
  have h1 : aux_sym_491 H Λ O.toSubring (m * (u' * H.aux_sym_9569 ν ϖ)) (H.aux_sym_9569 ν ϖ) :=
    ((aux_decl_979 hϖ a3 fun i _ p => ⟨p.1, lo p⟩).mul m).trans ⟨m, aux_lem_12449 inf_le_left a2, aux_eq_lem_6796 a2 aux_sym_5578 ϖ⟩
  obtain ⟨aux_sym_3657, aux_sym_9236, aux_sym_4183⟩ := ((h1.symm γ).mul (H.aux_sym_9569 (-ν) ϖ * u)).trans (c := 1) ⟨_, h, by simp only [mul_assoc, one_mul]⟩
  obtain ⟨s, nd, e, hs⟩ := aux_sym_6499 (H := H) (aux_sym_326 Λ (- -ν) 0)
  obtain ⟨a, p1, p2, rfl⟩ := aux_eq_zero_lem_1376 γ'.toAuxStruct77 nd hs a1
  rw [eq_of_list_lem_116, mul_assoc, mul_eq_one_comm.1 pi, mul_one, one_mul] at aux_sym_4183
  have aux_sym_838 := aux_mem_lem_1529 γ γ'.toAuxStruct77 nd hs (fun i q => by rw [p2 i q, mul_zero]) (aux_sym_4183 ▸ aux_mem_lem_2079 γ'.two aux_sym_9236)
  refine ((((aux_sym_7815.F fun i q => ⟨aux_ne_zero_lem_181 ((hs i).1 q), ((hs i).1 q).1, p1 i, dotProduct_neg (H.wt i) ν ▸ aux_sym_838 i⟩).mono e fun _ _ => id).mul aux_sym_7848
    ((W a2).mono le_rfl fun i a q => ⟨q.1, (aux_iff_lem_1787.1 q.2.1).1, q.2.2, mul_mem (aux_mem_lem_2558 hϖ (by rw [aux_sym_5578 _ q.2.1]; omega)) q.2.2⟩)).mul aux_sym_7848
    (.aux_sym_10408 γ'.toAuxStruct77 a3 fun i p a q => ⟨aux_ne_zero_lem_181 p, p.1, q, mul_mem (aux_mem_lem_2558 hϖ (neg_nonneg.2 (lo p))) q⟩)).mono (by omega) fun _ _ => id
theorem _root_.aux_sym_4729.aux_sym_5566.aux_sym_4794 : aux_sym_10849 (aux_sym_6157 · 4) auxDef_9268 rfl := fun n l H σ R₀ hR sz => by
  have hT := aux_lem_19178 hR sz
  obtain ⟨c, _, hc⟩ := local_ring_le_lem σ hR sz
  refine ⟨c + 5, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ p hp k S h1 h2 h g hg j => ?_⟩
  obtain ⟨γ, b⟩ := hc c le_rfl ℤ_[p] (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
    (hp.out.coprime_iff_not_dvd.2 fun z => by have := hp.out.dvd_factorial.1 z; omega)))
  have : ∀ j, ∀ g ∈ G H Λ ⊤, ∃ s ∈ S, idealDef_9 (Ideal.span {(p : ℤ_[p]) ^ (j + 1)}) g s := fun j => by
    induction j with
    | zero => simpa using h
    | succ j ih => exact fun g hg => γ.aux_sym_4794 (b Λ) hp.out (by omega) PadicInt.prime_p.not_unit h1 h2 j ih hg
  obtain ⟨s, a, e⟩ := this j g hg
  exact ⟨s, a, fun r t => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ j.le_succ) (e r t)⟩
end aux_sym_6671.aux_sym_5566.aux_sym_10
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_4729.aux_sym_5566 (aux_sym_10849 aux_sym_6157 Sc aux_lem_19178 aux_le_lem_8838 aux_le_lem_8572 aux_le_lem_7984 aux_le_lem_9093 aux_eq_lem_13728 mem_of_subring_lem_11)
open aux_sym_7836 (AuxNs4060)
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
open AuxNs2424 (auxDef_8242 AuxNs6111)
theorem _root_.aux_sym_4729.aux_sym_5566.aux_lem_357 : aux_sym_10849 (aux_sym_6157 · 5) AuxNs2424.auxDef_3104 rfl := fun n l H σ R₀ hR sz => by
  have hT := aux_lem_19178 hR sz
  obtain ⟨c, _, c0, h1⟩ := aux_le_lem_8572 σ sz hT.1
  obtain ⟨c', _ : c' ≤ aux_sym_6157 R₀ 4, -, h2⟩ := aux_sym_4729.aux_sym_5566.aux_sym_1814 n l H σ R₀ hR sz
  refine ⟨c + c', by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ F _ O ϖ aux_sym_3308 ok μ ν b m aux_sym_3055 aux_sym_2416 => ?_⟩
  obtain ⟨γ, δ⟩ := h1 _ le_self_add _ ok.aux_sym_303
  have γ' := γ.map O.toSubring.subtype
  have u : ∀ {ν ν'}, AuxNs6111 H Λ O.toSubring ϖ ν (H.aux_sym_9569 ν' ϖ) → aux_sym_8668 H Λ ν ν' := fun {ν ν'} h => by
    have k : ∀ {ν g}, AuxNs6111 H Λ O.toSubring ϖ ν g → ∃ η, aux_sym_8668 H Λ η ν ∧ (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ η) ∧
        AuxNs6111 H Λ O.toSubring ϖ η g := by
      rintro ν _ ⟨k, aux_sym_5336, k', aux_sym_5555, rfl⟩
      obtain ⟨η, a, d⟩ := σ.aux_sym_94 Λ 1 ν
      obtain ⟨s, s1, s2⟩ := γ.eq_of_subring_lem_8 a
      obtain ⟨s', aux_sym_7098, aux_sym_9858, -⟩ := γ'.aux_lem_3476 s1
      exact ⟨η, a, fun i p q => (em (H.wt i = 0)).elim (fun z => by simp [z]) fun z => d _ ⟨⟨i, rfl⟩, p, aux_sym_10.aux_lt_lem_574 q z⟩, _, mul_mem aux_sym_5336 s1, _,
        mul_mem aux_sym_7098 aux_sym_5555, by rw [mul_assoc k s, s2]; simp only [mul_assoc, ← mul_assoc s, aux_sym_9858, one_mul]⟩
    obtain ⟨η, a, p⟩ := k h
    obtain ⟨η', a', p'⟩ := k (ν := ν') ⟨1, one_mem _, 1, one_mem _, (by simp : H.aux_sym_9569 ν' ϖ = _)⟩
    obtain rfl := (h2 Λ F O ϖ aux_sym_3308 (ok.le le_add_self) _ (aux_lem_7219 (aux_sym_10.subring_mem_lem_12 ν' ϖ))).unique p p'
    exact a.symm.trans a'
  obtain ⟨-, h, hm⟩ := aux_sym_3308
  have : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  have m1 := fun i => (abs_le.1 (m i)).2
  have nb := fun ν g => γ.aux_sym_8017 (Λ := Λ) (g := g) δ h (fun a p => by
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 (hm.le p)
    exact (Units.inv_mul_cancel_left ϖ z.1).symm ▸ z.2) m1 ν
  obtain ⟨μ', a1, k, a2, y, a3, aux_sym_6438⟩ := nb (-ν) _ aux_sym_2416
  have aux_sym_5270 : H.aux_sym_9569 ν ϖ * k * H.aux_sym_9569 (-ν) ϖ ∈ AuxNs6851 H ν Λ O.toSubring ϖ :=
    aux_iff_lem_405.2 ⟨by simpa only [neg_neg] using a2.2, k, a2.1, by rw [mul_assoc, aux_eq_lem_9752, mul_one]⟩
  obtain ⟨r, r1, r2, aux_sym_1252⟩ := γ'.aux_eq_lem_9640 aux_sym_5270
  have aux_sym_6135 : r * b * H.aux_sym_9569 ν ϖ = H.aux_sym_9569 (ν + μ') ϖ * y := by
    rw [← aux_lem_19528, ← one_mul (_ * y), ← aux_sym_1252, mul_assoc r, mul_assoc r, mul_assoc (_ * k), ← mul_assoc (H.aux_sym_9569 (-ν) ϖ), ← mul_assoc (H.aux_sym_9569 (-ν) ϖ),
      aux_eq_lem_9752, one_mul, mul_assoc _ k, ← mul_assoc k, ← aux_sym_6438, ← mul_assoc (H.aux_sym_9569 ν ϖ), ← mul_assoc (H.aux_sym_9569 ν ϖ), aux_sym_10.aux_eq_lem_1721, one_mul]
  obtain ⟨μ'', aux_sym_8407, t, aux_sym_6691, z, aux_sym_5404, aux_sym_9087⟩ := nb (ν + μ') (r * b) (by
    obtain ⟨k, aux_sym_5336, k', aux_sym_5555, rfl⟩ := aux_sym_3055
    exact ⟨_, mul_mem r1.1 aux_sym_5336, k', aux_sym_5555, by simp only [mul_assoc]⟩)
  have q : ∀ {η t z}, t ∈ AuxNs6851 H (ν + μ') Λ O.toSubring ϖ → r * b = t * H.aux_sym_9569 η ϖ * z →
      ∃ y ∈ G H Λ O.toSubring, z * H.aux_sym_9569 ν ϖ = H.aux_sym_9569 (ν + μ' - η) ϖ * y := fun {η t z} p e => by
    obtain ⟨t', t1, -, t2⟩ := γ'.aux_eq_lem_9640 p
    obtain ⟨-, y', aux_sym_2778, y2⟩ := aux_iff_lem_405.1 t1
    refine ⟨_, mul_mem aux_sym_2778 a3, ?_⟩
    rw [sub_eq_neg_add, ← aux_lem_19528, mul_assoc, ← mul_assoc _ y', ← y2, mul_assoc t', ← aux_sym_6135, e]
    simp only [← mul_assoc t', ← mul_assoc (H.aux_sym_9569 (-η) ϖ), t2, aux_eq_lem_9752, one_mul]
  obtain ⟨y', aux_sym_2778, y2⟩ := q aux_sym_6691 aux_sym_9087
  obtain ⟨y'', h_step_28263, aux_sym_9215, -⟩ := γ'.aux_lem_3476 aux_sym_2778
  obtain ⟨s, s1, s2⟩ := γ.eq_of_subring_lem_8 (σ.aux_lem_16919 (Λ := Λ) (ν := ν + μ') (σ.aux_lem_26785 (p := (· ≤ 1)) a1.symm m1) (σ.aux_lem_26785 (p := (· ≤ 1)) aux_sym_8407.symm m1)
    ((add_sub_cancel_right ν μ').symm ▸ u ⟨z, aux_sym_5404, y'', h_step_28263, by rw [y2, mul_assoc, aux_sym_9215, mul_one]⟩))
  obtain ⟨s', aux_sym_7098, aux_sym_9858, -⟩ := γ'.aux_lem_3476 (aux_lem_12449 inf_le_left s1)
  have aux_sym_7089 : r * b = t * s * H.aux_sym_9569 μ' ϖ * (s' * z) := by rw [aux_sym_9087, mul_assoc t s, s2]; simp only [mul_assoc, ← mul_assoc s, aux_sym_9858, one_mul]
  have aux_sym_4226 := mul_mem aux_sym_6691 (aux_le_lem_7036 s1)
  exact ⟨μ', _, _, _, γ.eq_of_subring_lem_8 a1, aux_sym_5270, aux_sym_4226, aux_iff_lem_405.2 ⟨mul_mem aux_sym_7098 aux_sym_5404, by simpa only [add_sub_cancel_right] using q aux_sym_4226 aux_sym_7089⟩, by
    rw [mul_assoc _ (t * s), mul_assoc, ← aux_sym_7089, ← mul_assoc, r2, one_mul]⟩
open Polynomial in
theorem _root_.aux_sym_4729.aux_sym_5566.aux_sym_719 : aux_sym_10849 (aux_sym_6157 · 5) AuxNs2424.polyRingHomEvalDef_5 rfl := fun n l H σ R₀ hR sz => by
  have hT := aux_lem_19178 hR sz
  obtain ⟨c, _, c0, h1⟩ := aux_le_lem_8572 σ sz hT.1
  obtain ⟨c', _ : c' ≤ aux_sym_6157 R₀ 4, -, h2⟩ := aux_sym_4729.aux_sym_5566.aux_sym_6037 n l H σ R₀ hR sz
  refine ⟨c + 2 * c', by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ F _ O ϖ h ok ν k kl => ?_⟩
  have γ := (h1 _ le_self_add _ ok.unit').1
  have t2 := (γ.map (C : F →+* F[X])).two
  obtain ⟨s, s1, s2, t, t1, rfl⟩ := h2 Λ F O ϖ h (ok.le (by omega)) ν k kl.1 kl.2
  clear kl
  have cm : ∀ a ∈ O, C a ∈ (mapRingHom O.subtype).range := fun a p => ⟨C ⟨a, p⟩, map_C _⟩
  have aux_sym_8863 : 1 - X ∈ (mapRingHom O.subtype).range := sub_mem (one_mem _) ⟨X, map_X _⟩
  suffices ∃ B : aux_sym_5046 n F[X], (∀ i j, (B i j).natDegree ≤ 2 * s.length) ∧ (evalRingHom 0).mapMatrix B = (s.map fun p => x H p.1 p.2).prod * t ∧
      (evalRingHom 1).mapMatrix B = t ∧ B ∈ AuxNs6851 H ν Λ (mapRingHom O.subtype).range (Units.map (C : F →+* F[X]).toMonoidHom ϖ) from
    let ⟨B, a, b, d, e⟩ := this; ⟨B, fun i j => (a i j).trans (by omega), b, (show B.map (eval 1) = t from d).symm ▸ t1, e⟩
  clear s1
  induction s with
  | nil =>
    refine ⟨(C : F →+* F[X]).mapMatrix t, by simp, by ext; simp, by ext; simp, aux_le_lem_7036 (aux_lem_7219 ?_)⟩
    exact (aux_sym_10381 fun ν u a b => Submonoid.mem_comap.2 (aux_sym_10593 C ν u ▸ aux_mem_lem_1549 ν (cm _ a) (cm _ b)) : _ ≤ (T H _).comap (C : F →+* F[X]).mapMatrix) t1
  | cons p s ih =>
    obtain ⟨⟨p1, p2, aux_sym_838, aux_sym_2364⟩, s2⟩ := List.forall_mem_cons.1 s2
    obtain ⟨B, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := ih s2
    refine ⟨x H p.1 (C p.2 * (1 - X)) * B, fun i j => (congrArg natDegree Matrix.mul_apply).trans_le
      (natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_mul_le.trans ?_),
      by rw [map_mul, aux_sym_1708 _ t2, aux_sym_6691]; simp [mul_assoc], by rw [map_mul, aux_sym_1708 _ t2, aux_sym_5404]; simp [aux_eq_lem_213],
      mul_mem (aux_mem_lem_2770 p1 p2 (mul_mem (cm _ aux_sym_838) aux_sym_8863) (by rw [← mul_assoc, ← map_zpow]; exact mul_mem (C_mul (R := F) ▸ cm _ aux_sym_2364) aux_sym_8863)) aux_sym_9087⟩
    have e : x H p.1 (C p.2 * (1 - X)) i a = C ((1 : aux_sym_5046 n F) i a) + C (p.2 * (ad H.L F (Pi.single p.1 1)) i a) * (1 - X) +
        C (Ring.inverse 2 * p.2 ^ 2 * ((ad H.L F (Pi.single p.1 1)) ^ 2) i a) * (1 - X) ^ 2 := by
      have : (Ring.inverse 2 : F[X]) = C (Ring.inverse 2) := t2.mul_left_cancel (by
        rw [Ring.mul_inverse_cancel _ t2, ← map_ofNat C 2, ← map_mul, Ring.mul_inverse_cancel _ γ.two, map_one])
      simp only [x, aux_sym_7816, pow_two (Matrix.map _ _), Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, map_apply, smul_eq_mul, this, map_mul, map_sum,
        map_intCast, map_pow, one_apply, apply_ite C, map_one, map_zero]
      ring
    have : (x H p.1 (C p.2 * (1 - X)) i a).natDegree ≤ 2 := by rw [e]; compute_degree
    have := aux_sym_8407 a j
    rw [List.length_cons]; omega
end aux_sym_6671.aux_sym_5566
