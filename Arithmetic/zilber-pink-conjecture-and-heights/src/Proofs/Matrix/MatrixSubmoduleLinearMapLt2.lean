import Proofs.Polynomial.PolyMatrixFinrankEq3
import Proofs.Matrix.MatrixLinearMapRingHomEq14

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10665.Y
open Matrix
open aux_sym_6671.L (aux_sym_7426 aux_eq_lem_10532 aux_eq_lem_4990)
theorem aux_lt_lem_274 (red : auxDef_12687) (aux_sym_7538 : F.auxDef_3095) (cn : auxDef_10560) (h_step_5116 : subalgebraComplexDef_3) (bp : auxDef_6114) (D : AuxStruct54) (M : ℕ) (U : aux_sym_5898 D.n) (y : aux_sym_3583 D.n ℝ) (M0 : 0 < M)
    (h : D.aux_sym_5787 U y) : ∃ 𝒞 : Set D.AuxNs3719, 𝒞.Finite ∧ (∀ x ∈ D.aux_sym_179 U y, ∃ γ ∈ D.aux_sym_5807 M, aux_sym_47 γ '' D.aux_sym_179 U y = D.aux_sym_179 U y ∧
      ∃ a ∈ 𝒞, aux_sym_47 γ x ∈ a.set) ∧ ∀ a ∈ 𝒞, a.K ⊆ D.aux_sym_179 U y ∧ (∀ j, aux_sym_7755 (a.N j) ∈ U) ∧ ∃ k f, 0 < k ∧ D.AuxStruct153 M k f ∧ AuxNs1402 a k f := by
  have aux_sym_1524 := L.aux_lem_11768
  have lv := L.aux_lem_8125
  have aux_sym_6849 := L.aux_lem_25332
  obtain ⟨c, PP, c0, red⟩ := red D
  have ia := fun γ : D.aux_sym_5807 3 => (((lv D 3).1 γ.1).1 γ.2).1
  have ib := fun γ (g : γ ∈ D.aux_sym_5807 3) => (((lv D 3).1 γ⁻¹).1 (inv_mem g)).1
  have q : ∀ γ : aux_sym_5527 D.n, (aux_sym_4062 (aux_sym_5088 γ)).mulVec = aux_sym_47 γ := fun γ => by
    rw [show aux_sym_4062 (aux_sym_5088 γ) = aux_sym_7426 ℝ γ by ext; simp [aux_sym_4062, aux_sym_5088]]; rfl
  have aux_sym_8248 := fun γ : D.aux_sym_5807 3 => aux_sym_6849 D D _ U y ((lv D 3).2 _ (ia γ)) h
  choose 𝒞 f1 f2 aux_sym_2616 using fun p : aux_sym_5527 D.n × D.aux_sym_5807 3 => bp D M p.1 c _ _ M0 c0 (aux_sym_8248 p.2).1
  have : NeZero M := ⟨M0.ne'⟩
  obtain ⟨T, T1, aux_sym_1183, aux_sym_6445⟩ := Set.Finite.exists_subset_finite_image_eq
    (s := {p : aux_sym_5527 D.n × D.aux_sym_5807 3 | p.1 ∈ PP ∧ (aux_sym_47 p.2.1 '' D.aux_sym_179 U y ∩ {x | D.aux_sym_22 p.1 c x}).Nonempty})
    (f := fun p => (p.1, aux_sym_47 p.2.1 '' D.aux_sym_179 U y, aux_sym_7426 (ZMod M) p.2.1)) ((PP.finite_toSet.prod ((PP.finite_toSet.biUnion
      fun P _ => aux_sym_7538 D P c U y c0 h).prod Set.finite_univ)).subset (Set.image_subset_iff.2 fun p m =>
        ⟨m.1, Set.mem_biUnion m.1 ⟨⟨_, ia p.2, rfl⟩, m.2⟩, trivial⟩)) subset_rfl
  refine ⟨⋃ p ∈ T, linearMapNormDef aux_sym_1524 (ib _ p.2.2) '' 𝒞 p, aux_sym_1183.biUnion fun p _ => (f1 p).image _, fun x hx => ?_, fun a m => ?_⟩
  · obtain ⟨γ, g, P, hP, r⟩ := red x hx.1
    obtain ⟨p, hp, e⟩ := aux_sym_6445.ge ⟨(P, ⟨γ, g⟩), ⟨hP, _, ⟨x, hx, rfl⟩, r⟩, rfl⟩
    obtain ⟨rfl, e1, e2⟩ : p.1 = P ∧ aux_sym_47 p.2.1 '' D.aux_sym_179 U y = aux_sym_47 γ '' D.aux_sym_179 U y ∧ aux_sym_7426 (ZMod M) p.2.1 = aux_sym_7426 (ZMod M) γ := by
      simpa only [Prod.mk.injEq] using e
    obtain ⟨a, ha, t, t0, x', m, tr⟩ := f2 p (aux_sym_47 γ x) (by rw [← (aux_sym_8248 p.2).2.1, q, e1]; exact ⟨x, hx, rfl⟩) r
    refine ⟨p.2.1⁻¹ * γ, ((lv D M).1 _).2 ⟨ia ⟨_, mul_mem (inv_mem p.2.2) g⟩, fun i j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩, by rw [L.aux_sym_10662, ← e1, ← L.aux_sym_10662, inv_mul_cancel, L.aux_sym_324], _,
      Set.mem_biUnion hp ⟨a, ha, rfl⟩, t, t0, _, ⟨x', m, rfl⟩, ?_⟩
    · have := aux_eq_lem_4990 (R := ZMod M) p.2.1⁻¹ γ
      rw [← e2, (aux_eq_lem_10532 _).2, ← L.aux_eq_lem_9070] at this
      rw [Matrix.sub_apply, Int.cast_sub]; exact sub_eq_zero.2 (congrFun (congrFun this i) j)
    · rw [← aux_sym_2966]
      exact (congrArg (D.aux_sym_1065 · _ _) (eq_of_complex_lem_101 aux_sym_1524 (ib _ p.2.2) a _)).mpr (of_complex_lem_970 aux_sym_1524 (ib _ p.2.2) a _ (a.aux_sym_1588.2 m) tr).2
  · obtain ⟨p, -, a, ha, rfl⟩ := Set.mem_iUnion₂.1 m
    obtain ⟨aux_sym_8407, aux_sym_6691, k, f, aux_sym_5270, hf, l⟩ := aux_sym_2616 p a ha
    refine ⟨?_, fun j => ?_, k, _, aux_sym_5270, ((h_step_5116 D).2.2 _ k f (ib _ (inv_mem p.2.2))).2.1 M hf,
      aux_lem_24706 aux_sym_1524 cn h_step_5116 _ (ib _ (inv_mem p.2.2)) l⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨x', hx', rfl⟩ := (aux_sym_8248 p.2).2.1.ge (aux_sym_8407 hx)
      rwa [q, aux_sym_2966, inv_mul_cancel, aux_eq_lem_1810]
    · obtain ⟨x, hx, e⟩ := aux_sym_6691 j
      have : aux_sym_7755 ((linearMapNormDef aux_sym_1524 (ib _ p.2.2) a).N j) = aux_sym_7426 ℚ p.2.1⁻¹ *ᵥ aux_sym_7755 (a.N j) :=
        funext fun i => RingHom.map_mulVec (Int.castRingHom ℚ) _ (a.N j) i
      rwa [this, ← e, show (aux_sym_5088 p.2.1).mulVecLin x = aux_sym_7426 ℚ p.2.1 *ᵥ x from rfl, mulVec_mulVec, (aux_eq_lem_10532 _).2, one_mulVec]
end aux_sym_6671.aux_sym_10665.Y
namespace aux_sym_6671.aux_sym_6529.aux_sym_6270
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A
open W (aux_sym_11009 auxDef_194 aux_sym_8415)
open aux_sym_10665.P (aux_sym_4150)
open aux_sym_2962.AuxNs4467 (aux_sym_9224)

variable {H D : AuxStruct54} {z : aux_sym_3583 D.n ℝ} {q : ℝ} {x : aux_sym_3583 H.n ℝ}
theorem aux_sym_9407.aux_sym_2332 {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : aux_sym_9407 H D φ z q) (y : aux_sym_3583 H.n ℝ) : aux_sym_2332 D.L (φ *ᵥ y + z) * φ = φ * aux_sym_2332 H.L y :=
  aux_eq_lem_3490 aux_eq_lem_14783 (aux_eq_lem_2081 _ (aux_eq_lem_6751 (h.aux_sym_2692 y)))
theorem aux_sym_9407.aux_sym_9137 {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : aux_sym_9407 H D φ z q) (y : aux_sym_3583 H.n ℝ) :
    φᵀ * aux_sym_9137 D.L (φ *ᵥ y + z) * φ = q • aux_sym_9137 H.L y := by
  rw [L.aux_sym_9137, L.aux_sym_9137, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ φ, h.aux_sym_2332, ← Matrix.mul_assoc, h.aux_sym_9261,
    smul_neg, smul_mul_assoc]
theorem aux_sym_9407.aux_decl_16 {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : aux_sym_9407 H D φ z q) (q0 : 0 < q) (m : φ *ᵥ x + z ∈ D.X) : x ∈ H.X := by
  have aux_sym_3129 := aux_sym_10142 (h.mem _ aux_sym_4150)
  obtain ⟨b, k, e⟩ := (aux_lem_25823 _ D.L _ aux_sym_3129).1.surjOn ((aux_eq_lem_12938 (h.mem _ aux_sym_4150)).ge m)
  obtain ⟨b, rfl⟩ := (((aux_lem_25823 _ D.L _ aux_sym_3129).2.2.2.2.2.2 b k).2.2 (LinearMap.range φ.mulVecLin)
    (by rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; exact ⟨_, (aux_sym_6373 (h.hom u) v).symm⟩) (by rintro _ ⟨v, rfl⟩; exact ⟨_, (aux_sym_6373 (h.aux_sym_2692 _) v).symm⟩)).1
    ⟨x - H.y₀, by rw [e, map_sub, add_sub_add_right_eq_sub]; rfl⟩
  rw [aux_eq_lem_3024 aux_sym_3129, mulVecLin_apply] at k
  have k' : b ∈ aux_sym_3452 H.L H.y₀ := ⟨h.inj (by rw [← aux_sym_6373 (h.aux_sym_2332 _), mulVec_neg]; exact k.1), by
    have := (k.2.conjTranspose_mul_mul_same h.inj).smul (inv_pos.2 q0)
    rwa [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ φ, aux_eq_lem_11273 aux_eq_lem_14783 (h.hom b), ← Matrix.mul_assoc,
      h.aux_sym_9137, smul_mul_assoc, inv_smul_smul₀ q0.ne'] at this⟩
  refine (aux_lem_2630 H.mem).1.ge ⟨b, k', ((aux_iff_lem_883 k').2 (h.inj ?_)).symm⟩
  have := (aux_iff_lem_883 k).1 e.symm
  rwa [mulVec_add, mulVec_add, aux_sym_6373 (aux_eq_lem_11273 aux_eq_lem_14783 (h.hom b)), aux_sym_6373 (aux_eq_lem_3490 aux_eq_lem_14783 (h.hom b)), sub_mulVec _ _ z, add_mulVec _ _ z, h.aux_sym_364,
    sub_zero, add_zero, add_left_inj] at this
theorem top (s : auxDef_194 H) {U : aux_sym_5898 H.n} (h : ∀ y ∈ H.X, y ∈ aux_sym_4713 U) : U = ⊤ := by
  have a : aux_sym_2962.AuxNs4467.aux_decl_187 H ≤ aux_sym_4713 (sInf {U | ∀ y ∈ H.X, y ∈ aux_sym_4713 U}) := Submodule.span_le.2 fun y m => aux_iff_lem_1676.2 fun _ k => k y m
  have b : ∀ V, (∀ y ∈ H.X, y ∈ aux_sym_4713 V) → sInf {U | ∀ y ∈ H.X, y ∈ aux_sym_4713 U} ≤ V := fun _ k => sInf_le k
  refine top_unique ((((s.2 _ fun x => b (Submodule.comap (ad H.L ℚ x).mulVecLin _) fun y m => comap_iff_of_matrix_lem.2
    (aux_eq_lem_11692 (L := H.L) x ▸ a (aux_sym_2962.AuxNs4467.aux_decl_323 _ (Submodule.subset_span m)))).resolve_left fun e => s.1 ?_).ge).trans (b _ h))
  have := a (Submodule.subset_span aux_sym_4150)
  rw [e] at this
  exact (aux_lem_31391 (W := ⊥)).2 (by rintro _ rfl; exact funext fun _ => Rat.cast_zero) this
theorem aux_eq_lem_7178 {A A' : aux_sym_5046 H.n ℚ} {M : ℕ} (e : A * A' = 1) (a : H.Hom H A) (a' : H.Hom H A') (c : ∀ i j, ∃ m : ℤ, (A - 1) i j = M * m)
    (c' : ∀ i j, ∃ m : ℤ, (A' - 1) i j = M * m) : ∃ γ ∈ H.aux_sym_5807 M, aux_sym_3395 γ = A := by
  choose B b using c
  choose B' b' using c'
  let f : aux_sym_5046 H.n ℤ →+* aux_sym_5046 H.n ℚ := (Int.castRingHom ℚ).mapMatrix
  have i : Function.Injective f := Matrix.map_injective Int.cast_injective
  have t : ∀ (A : aux_sym_5046 H.n ℚ) (B : aux_sym_5046 H.n ℤ), (∀ i j, (A - 1) i j = M * B i j) → f (1 + (M : ℤ) • B) = A := fun A B b => by
    rw [map_add, map_one]
    exact (eq_add_of_sub_eq' (Matrix.ext fun i j => (b i j).trans (Int.cast_mul (M : ℤ) _).symm)).symm
  have u := i (by rw [map_mul, t A (of B) b, t A' (of B') b', e, map_one] : f ((1 + (M : ℤ) • of B) * (1 + (M : ℤ) • of B')) = f 1)
  let γ : aux_sym_5527 H.n := ⟨_, _, u, mul_eq_one_comm.1 u⟩
  have g : aux_sym_3395 γ = A := t A B b
  have g' : ∀ y, aux_sym_47 γ y = aux_sym_4062 A *ᵥ y := fun y => by rw [← g, aux_sym_6386]; rfl
  refine ⟨γ, Subgroup.subset_closure ⟨⟨fun x => i ?_, Set.Subset.antisymm (Set.image_subset_iff.2 fun y m => Set.mem_preimage.2 (Set.mem_of_eq_of_mem (g' y) (a.2 y m)))
    fun y m => ⟨_, a'.2 y m, (g' _).trans (show aux_sym_4062 A *ᵥ aux_sym_4062 A' *ᵥ y = y by
      rw [mulVec_mulVec, ← aux_eq_lem_15563, e, aux_eq_lem_4667, one_mulVec])⟩⟩, fun i j => ⟨B i j, by
        rw [show γ.1 = 1 + (M : ℤ) • of B from rfl, add_sub_cancel_left]; rfl⟩⟩, g⟩
  rw [map_mul, map_mul, ← aux_sym_10665.Y.aux_eq_lem_15097, ← aux_sym_10665.Y.aux_eq_lem_15097, show f γ.1 = A from g, a.1, ← g]
  exact congrArg (ad H.L ℚ · * _) (funext fun i => (RingHom.map_mulVec (Int.castRingHom ℚ) _ x i).symm)
theorem aux_lem_1216 {a b : ℕ} (φ : Matrix (Fin a) (Fin b) ℚ) : ∃ d : ℕ, 0 < d ∧ ∀ i j, (d : ℚ) * φ i j ∈ (⊥ : Subring ℚ) :=
  (aux_sym_7990.aux_iff_lem_1642.1 ⟨∏ p : Fin a × Fin b, (φ p.1 p.2).den, Finset.prod_pos fun _ _ => Rat.pos _, le_rfl, fun i j =>
    Finset.dvd_prod_of_mem (fun p : Fin a × Fin b => (φ p.1 p.2).den) (Finset.mem_univ (i, j))⟩).imp fun _ h => ⟨h.1, h.2.2⟩
variable {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
theorem aux_decl_284 (s : auxDef_194 H) (r : φ.rank = H.n) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) : ∃ K, 0 < K ∧ ∀ γ ∈ D.aux_sym_5807 K,
    aux_sym_47 γ '' ((aux_sym_4062 φ).mulVec '' H.X) = (aux_sym_4062 φ).mulVec '' H.X → ∃ γ' ∈ H.aux_sym_5807 3, aux_sym_3395 γ * φ = φ * aux_sym_3395 γ' := by
  obtain ⟨ψ, i⟩ := aux_lem_32772 r
  obtain ⟨⟨d, d0, hd⟩, d', d1, hd'⟩ := aux_lem_1216 ψ, aux_lem_1216 φ
  have c : ∀ A B : aux_sym_5046 H.n ℚ, φ * A = φ * B → A = B := fun A B k => by
    rw [← one_mul A, ← i, Matrix.mul_assoc, k, ← Matrix.mul_assoc, i, one_mul]
  have k : ∀ γ ∈ D.aux_sym_5807 (3 * (d * d')), aux_sym_47 γ '' ((aux_sym_4062 φ).mulVec '' H.X) = (aux_sym_4062 φ).mulVec '' H.X → aux_sym_3395 γ * φ = φ * (ψ * (aux_sym_3395 γ * φ)) ∧
      H.Hom H (ψ * (aux_sym_3395 γ * φ)) ∧ ∀ i j, ∃ m : ℤ, (ψ * (aux_sym_3395 γ * φ) - 1 : aux_sym_5046 H.n ℚ) i j = (3 : ℕ) * m := fun γ m e => by
    obtain ⟨m1, aux_sym_1112⟩ := ((aux_lem_8125 D _).1 γ).1 m
    replace e : ∀ y ∈ H.X, ∃ x ∈ H.X, aux_sym_4062 φ *ᵥ x = aux_sym_4062 (aux_sym_3395 γ * φ) *ᵥ y := fun y p => by
      rw [aux_eq_lem_15563, aux_sym_6386, ← mulVec_mulVec]; exact e.le ⟨_, ⟨y, p, rfl⟩, rfl⟩
    have w : aux_sym_3395 γ * φ = φ * (ψ * (aux_sym_3395 γ * φ)) := mulVec_injective (funext fun v => by
      obtain ⟨u, -, p⟩ := (top s (U := ((⊤ : aux_sym_5898 H.n).map φ.mulVecLin).comap (aux_sym_3395 γ * φ).mulVecLin) fun y p => comap_iff_of_matrix_lem.2
        (aux_lem_7492 φ ▸ (e y p).imp fun _ t => ⟨aux_lem_29828, t.2⟩)).ge (Submodule.mem_top (x := v))
      rw [← mulVec_mulVec _ φ, ← mulVec_mulVec _ ψ, ← show φ *ᵥ u = (aux_sym_3395 γ * φ) *ᵥ v from p, mulVec_mulVec u ψ, i, one_mulVec])
    refine ⟨w, ⟨fun x => c _ _ ?_, fun y p => ?_⟩, fun i j => ?_⟩
    · rw [← aux_lem_7356 w (a x).symm, ← aux_lem_7356 (a _).symm w, ← aux_sym_6373 w]
      exact congrArg (· * φ) (aux_eq_lem_13218 m1 _)
    · obtain ⟨x, hx, t⟩ := e y p
      change aux_sym_4062 _ *ᵥ y ∈ _
      rwa [aux_eq_lem_15563, ← mulVec_mulVec, ← t, mulVec_mulVec, ← aux_eq_lem_15563, ‹ψ * φ = 1›, aux_eq_lem_4667, one_mulVec]
    choose B b using aux_sym_1112
    obtain ⟨m, t⟩ := Subring.mem_bot.1 (sum_mem (t := Finset.univ) fun u _ => mul_mem (hd i u) (sum_mem (t := Finset.univ) fun v _ =>
      mul_mem (intCast_mem _ (B u v)) (hd' v j)))
    refine ⟨m, ?_⟩
    rw [t, ← ‹ψ * φ = 1›, ← Matrix.mul_sub, ← Matrix.one_mul φ, ← Matrix.mul_assoc, mul_one, ← Matrix.sub_mul, Matrix.one_mul]
    simp only [mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [show (aux_sym_3395 γ - 1) u v = ((γ.1 - 1) u v : ℤ) by simp [aux_sym_3395, one_apply], b]
    push_cast; ring
  refine ⟨3 * (d * d'), by positivity, fun γ m e => ?_⟩
  obtain ⟨⟨p1, p2, aux_sym_838⟩, r1, r2, aux_sym_1252⟩ := k γ m e, k γ⁻¹ (inv_mem m) (by rw [← congrArg (aux_sym_47 γ⁻¹ '' ·) e, ← aux_sym_10662, inv_mul_cancel, aux_sym_324])
  obtain ⟨γ', g, t⟩ := aux_eq_lem_7178 (c _ _ (by rw [← aux_lem_7356 p1 r1, show aux_sym_3395 γ * aux_sym_3395 γ⁻¹ = 1 from (aux_eq_lem_10532 γ).1, aux_eq_lem_14783])) p2 r2 aux_sym_838 aux_sym_1252
  exact ⟨γ', g, t ▸ p1⟩
variable {N X : ℕ} (s' : auxDef_194 H) (s : auxDef_194 D) (b : aux_sym_8415 H D φ N X)
include s' s b
theorem aux_lem_30637 : aux_sym_9407 H D (aux_sym_4062 φ) 0 (D.n / H.n : ℕ) ∧ 0 < D.n / H.n ∧ ∀ A : aux_sym_5046 D.n ℝ, (∀ T, aux_sym_9224 D T → A * T = T * A) → A * aux_sym_4062 φ = 0 → A = 0 := by
  obtain ⟨r, e, t, p, e1, -, S, k⟩ := aux_decl_200 s' s b
  have n0 := aux_sym_7990.aux_sym_10535 s
  have : NeZero D.n := ⟨n0.ne'⟩
  obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e1.trans_ne one_ne_zero)
  have d : H.n ∣ D.n := ⟨_, (k _ (S i).pm).symm.trans (mul_comm _ _)⟩
  have h := fun x => (aux_eq_lem_6556 (α := φ) ⟨b.2.2.1, b.2.2.2.1⟩ x).symm
  obtain ⟨ψ, l⟩ := aux_lem_32772 b.2.1
  refine ⟨⟨h, by rw [aux_eq_zero_lem_1359, Matrix.zero_mul], fun y m => (add_zero (aux_sym_4062 φ *ᵥ y)).symm ▸ b.2.2.2.1 y m, Function.LeftInverse.injective
    (g := (aux_sym_4062 ψ).mulVec) fun v => by rw [mulVec_mulVec, ← aux_eq_lem_15563, l, aux_eq_lem_4667, one_mulVec], aux_lem_10768 fun u v => ?_⟩,
    Nat.div_pos (Nat.le_of_dvd n0 d) (aux_sym_7990.aux_sym_10535 s'), fun A c z => ?_⟩
  · have n1 : (H.n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (aux_sym_7990.aux_sym_10535 s').ne'
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, smul_mulVec, dotProduct_smul, trace_eq_lem_82, trace_eq_lem_82,
      Nat.cast_div d n1, smul_eq_mul, div_mul_eq_mul_div, ← aux_sym_7990.aux_sym_1026 s' s b (aux_lem_7356 (h u) (h v)) fun P c => by
        rw [← mul_assoc, ← c, mul_assoc, ← c, mul_assoc], mul_div_cancel_left₀ _ n1]
  · rw [← mul_one A, ← e1, Finset.mul_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [← (S j).aux_sym_6886, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c _ (p j).1, Matrix.mul_assoc _ A, z]; simp
end aux_sym_6671.aux_sym_6529.aux_sym_6270
