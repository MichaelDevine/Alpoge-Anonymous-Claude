import Proofs.Padic.PadicMatrixSubmoduleEq3
import Proofs.General.AuxLemmas1492
import Proofs.MvPolynomial.MvpolyMatrixFinrankEqZero2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2639 aux_sym_6671.E aux_sym_6671.E.AuxNs2752 aux_sym_6671.Top.U Module aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2639.R
open W (aux_sym_8415 aux_sym_816 auxDef_194)
variable {l : ℕ} [Fact l.Prime] {S : aux_sym_10109} {D D₁ : AuxStruct54} {k : AuxStruct297} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {C : D.AuxNs171}
variable (l C k y) in
def aux_sym_3262 : aux_sym_6650 D.n (auxDef_8242 l) := Submodule.span (auxDef_8242 l) ((algebraMap ℚ_[l] (auxDef_8242 l) ∘ ·) '' (aux_decl_27 l C k y : Set _))
theorem aux_mem_lem_1246 {a} (h : a ∈ aux_decl_27 l C k y) : aux_sym_1197 l ∘ a ∈ aux_sym_3262 l k y C := Submodule.subset_span ⟨a, h, rfl⟩
theorem aux_mem_lem_2358 {g : aux_sym_5046 D.n ℚ_[l]} (h : ∀ a ∈ aux_decl_27 l C k y, g *ᵥ a ∈ aux_decl_27 l C k y) : ∀ v ∈ aux_sym_3262 l k y C, g.map (aux_sym_1197 l) *ᵥ v ∈ aux_sym_3262 l k y C :=
  (Submodule.span_le (p := (aux_sym_3262 l k y C).comap (g.map (aux_sym_1197 l)).mulVecLin)).2 fun _ ⟨a, u, e⟩ =>
    Submodule.subset_span ⟨_, h a u, e ▸ aux_eq_lem_2050 (aux_sym_1197 l) g a⟩
theorem aux_mem_lem_1349 {X} (c : X ∈ aux_decl_138 D.L (auxDef_8242 l)) : ∀ v ∈ aux_sym_3262 l k y C, X *ᵥ v ∈ aux_sym_3262 l k y C :=
  aux_mem_lem_651 (fun ω w => eq_of_matrix_ring_hom_lem_15 (aux_sym_1197 l) ω ▸ aux_mem_lem_2358 (aux_mem_lem_676 (aux_sym_3892.1 w))) c
theorem aux_le_lem_9264 (aux_sym_3795 : auxDef_306) : aux_sym_3262 l k y C ≤ aux_sym_9307 D.L (aux_sym_3262 l k y C) := Submodule.span_le.2 fun _ ⟨a, u, e⟩ => E7.aux_iff_lem_1782.2 fun v w => by
  have := aux_mem_lem_2358 (E7.aux_iff_lem_1782.1 (aux_le_lem_76 aux_sym_3795 u)) v w
  rwa [aux_eq_lem_10227, show aux_sym_1197 l ∘ a = _ from e] at this
theorem aux_sym_5442 (aux_sym_8942 : linearMapPrimeDef) (aux_sym_5381 : linearMapPrimeDef_3 S) (aux_sym_10991 : Top.AuxNs3660 D U) (cr : aux_sym_10278.AuxNs363 D) (mt : D.aux_decl_364 y = U) (aux_sym_6281 : aux_sym_10920 D y U) (aux_sym_10199 : (S.C D).AuxStruct101 k y)
    (aux_sym_6833 : ¬ ∃ g m, Nonempty (aux_sym_2281.aux_sym_280 D.L D.y₀ g m)) (a) : a ∈ aux_decl_27 l (S.C D) k y :=
  mem_of_submodule_alg_hom_lem_5 (B := auxDef_8242 l) ((eq_of_linear_map_lem_14 D.mem (V := aux_sym_3262 l k y (S.C D)) fun ε c i d x => aux_sym_6709 (fun _ u => aux_mem_lem_1349 c _ (aux_mem_lem_1246 u))
    (((aux_sym_5381 D U y k l ε aux_sym_10991 cr mt aux_sym_6281 aux_sym_10199 ⟨i, aux_sym_3892.1 c, d⟩).resolve_right fun ⟨h_step_11544, a, h, h_step_36266, _, _, a0, ht, hl, aux_sym_10535⟩ => aux_sym_10535 (aux_sym_8942 D l ε h_step_11544 a
      (aux_sym_6709 (fun _ _ => LinearMap.mem_range_self ε.mulVecLin _) a0) h h_step_36266 y aux_sym_10199.1 (aux_lem_29400 cr) aux_sym_6833 ⟨i, aux_sym_3892.1 c, d⟩ hl ht)).ge
        ⟨x, rfl⟩)).ge trivial)
omit [Fact l.Prime] in
theorem aux_lem_32772 {α : aux_sym_3340 D₁ D} (h : ∀ a, α *ᵥ a = 0 → a = 0) (K : Type) [Field K] [CharZero K] : ∃ ψ : aux_sym_9930 D₁.n D.n K, ψ * aux_sym_3042 K α = 1 := by
  obtain ⟨f, e⟩ := α.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  refine ⟨aux_sym_3042 K (LinearMap.toMatrix' f), (eq_of_matrix_lem_643 _ _).symm.trans ((congrArg _ (ext_iff_mulVec.2 fun a => ?_)).trans aux_eq_lem_9661)⟩
  rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]
  exact LinearMap.congr_fun e a
theorem aux_sym_10299 (on : aux_sym_2281.auxDef_3747) (aux_sym_4002 : auxDef_5492) (aux_sym_8421 : aux_sym_3388) (aux_sym_8942 : linearMapPrimeDef) (aux_sym_5381 : linearMapPrimeDef_3 S) (aux_sym_4837 : aux_sym_2639.auxDef_407) (hm : finrankDef_56 S) (aux_sym_6360 : auxDef_13449) (aux_sym_10448 : auxDef_194 D)
    (t : D.AuxNs458 ⊤ y) (mt : D.aux_decl_364 y = ⊤) (aux_sym_10199 : (S.C D).AuxStruct101 k y) (aux_sym_1793 : ¬ aux_sym_4890 D ⊤ y) (a) : a ∈ aux_decl_27 l (S.C D) k y := by
  obtain ⟨D₂, ι, X, aux_sym_10991, cr, aux_sym_10091⟩ := aux_sym_4837 D aux_sym_10448 fun ⟨_, _, ⟨c⟩⟩ => aux_sym_1793 (aux_lem_32513 on c aux_sym_10199.1)
  have hι : D.Hom D₂ ι := ⟨aux_sym_10091.2.2.1, aux_sym_10091.2.2.2.1⟩
  have aux_sym_2211 : Top.U.aux_sym_10518 D.L D₂.L ι := hι.1
  have inj : ∀ a, ι *ᵥ a = 0 → a = 0 := LinearMap.ker_eq_bot'.1 (Submodule.finrank_eq_zero.1 (by
    have := ι.mulVecLin.finrank_range_add_finrank_ker
    rwa [show finrank ℚ (LinearMap.range ι.mulVecLin) = _ from aux_sym_10091.2.1, finrank_fin_fun, add_eq_left] at this))
  obtain ⟨η, hη⟩ := aux_exists_lem_182 aux_sym_10199
  obtain ⟨k', aux_sym_5336, -, aux_sym_4725, -⟩ := (hm D D₂ ι hι).choose_spec y k η aux_sym_10199 hη
  have aux_sym_7635 := E7.aux_lem_15314 aux_sym_10199 aux_sym_5336 aux_sym_4725.2.1
  have aux_sym_1112 : D₂.aux_decl_364 (aux_sym_816 ι y) = LinearMap.range ι.mulVecLin := le_antisymm (aux_le_lem_7911 ⟨aux_sym_4725.1, aux_sym_10991.1.1, by
    rw [← Submodule.map_top, aux_lem_7492]; exact ⟨y, aux_lem_29828, rfl⟩⟩) (by rw [← Submodule.map_top, ← mt]; exact aux_le_lem_10163 hι aux_sym_10199.1)
  have aux_sym_6281 : aux_sym_10920 D₂ (aux_sym_816 ι y) (LinearMap.range ι.mulVecLin) := by
    refine ⟨⟨Submodule.map_top ι.mulVecLin ▸ (aux_lem_6514 hι aux_sym_10199.1).aux_sym_10867 t, fun z => aux_sym_10448.1 (funext fun i => absurd (congrFun
      (inj (Pi.single i 1) (z.le ⟨_, rfl⟩)) i) (by simp))⟩, fun V v le _ ⟨b, e⟩ => e ▸ ((aux_sym_10448.2 (V.comap ι.mulVecLin) fun x z u =>
        show ι *ᵥ _ ∈ V from ?_).resolve_left fun z => v.2 (eq_bot_iff.2 fun c u => ?_)).ge (Submodule.mem_top (x := b))⟩
    · rw [aux_sym_2211.aux_sym_1028]
      exact aux_iff_lem_523.1 (aux_le_lem_7911 (aux_lem_2987 v.1.1) (aux_sym_1112.ge ⟨x, rfl⟩)) _ u
    · obtain ⟨c, rfl⟩ := le u
      rw [(Submodule.mem_bot ℚ).1 (z.le u), map_zero]
      exact zero_mem _
  obtain ⟨ψ, i⟩ := aux_lem_32772 inj ℚ_[l]
  have e : aux_sym_10368 ι ℚ_[l] *ᵥ ((aux_sym_9261 D₂.L ℚ_[l])⁻¹ * ψᵀ * aux_sym_9261 D.L ℚ_[l]) *ᵥ a = a := by
    rw [mulVec_mulVec, aux_sym_10368, Matrix.mul_assoc _ ψᵀ, Matrix.mul_assoc, ← Matrix.mul_assoc (aux_sym_9261 D₂.L _), mul_nonsing_inv _ (det_ne_zero_lem_7 D₂.mem).isUnit,
      Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ ψᵀ, ← transpose_mul, i, transpose_one, Matrix.one_mul,
      nonsing_inv_mul _ (det_ne_zero_lem_7 D.mem).isUnit, one_mulVec]
  rw [← e, ← mulVecLin_apply, ← Submodule.mem_comap]
  refine aux_le_lem_10230 (fun ω w g' ⟨u', ⟨σ, f, q⟩, t'⟩ b s => ?_) (aux_sym_5442 aux_sym_8942 aux_sym_5381 aux_sym_10991 cr aux_sym_1112 aux_sym_6281 aux_sym_4725 (fun ⟨_, _, ⟨c⟩⟩ => aux_sym_1793 ((aux_lem_6514 hι aux_sym_10199.1).aux_decl_139
    (U' := ⊤) (fun a _ => inj a) (fun _ _ => trivial) (aux_lem_32513 on c aux_sym_4725.1))) _)
  obtain ⟨u, p⟩ := (aux_sym_8421 D _ k' y aux_sym_7635).2.1 σ f
  obtain ⟨g, tg⟩ := aux_exists_lem_238 (l := l) p
  have m : g ∈ aux_sym_6952 l (S.C D) k y := aux_lem_32218 aux_sym_5336 ⟨u, ⟨σ, f, p⟩, tg⟩
  obtain ⟨β, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_eq_lem_1215 aux_sym_4002 hι p q tg t'
  obtain rfl : ι = β := ext_iff_mulVec.2 fun x => aux_eq_lem_6709 aux_sym_2211 aux_sym_8407.1 aux_sym_6691 x (mt.ge trivial)
  obtain ⟨a₁, s₁, r⟩ := aux_lem_26527 D.mem i (aux_lem_21427 m) aux_sym_5404 s
  obtain rfl : b = aux_sym_3042 _ ι *ᵥ a₁ := aux_injective_lem_139 D₂.mem (ext_iff_mulVec.2 (aux_sym_9875 (V := LinearMap.eqLocus (ad D₂.L _ b).mulVecLin
    (ad D₂.L _ (aux_sym_3042 _ ι *ᵥ a₁)).mulVecLin) fun v => aux_lem_21184 (by
      rintro _ ⟨X, x, c, rfl⟩
      show ad D₂.L _ b *ᵥ _ = ad D₂.L _ (aux_sym_3042 _ ι *ᵥ a₁) *ᵥ _
      rw [← aux_sym_2247, ← aux_sym_2247, ← aux_eq_lem_14165 (aux_mem_lem_1184 (aux_sym_3892.2 c)), ← aux_eq_lem_14165 (aux_mem_lem_1184 (aux_sym_3892.2 c)), ← (aux_sym_2211.aux_decl_221 _).aux_sym_1028, mulVec_mulVec _ (ad _ _ b), r,
        ← mulVec_mulVec]) v (aux_sym_10091.2.2.2.2.2 trivial)))
  rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec]
  exact aux_mem_lem_651 (fun ω w => aux_mem_lem_676 (aux_sym_3892.1 w)) (aux_mem_lem_2008 aux_sym_2211 (aux_mem_lem_1184 (aux_sym_3892.2 w))) _ (lie_mem' m s₁)
set_option maxHeartbeats 800000 in
theorem aux_sym_5170 (on : aux_sym_2281.auxDef_3747) (aux_sym_4002 : auxDef_5492) (aux_sym_8421 : aux_sym_3388) (aux_sym_8942 : linearMapPrimeDef) (aux_sym_5381 : linearMapPrimeDef_3 S) (X : aux_sym_2639.Ext S) (aux_sym_6360 : auxDef_13449) (ex : AuxNs5436 D U y) (aux_sym_6281 : aux_sym_10920 D y U)
    (aux_sym_10199 : (S.C D).AuxStruct101 k y) : ∃ (D₁ : AuxStruct54) (φ : aux_sym_3340 D₁ D), Top.U.aux_sym_10518 D₁.L D.L φ ∧ LinearMap.range φ.mulVecLin = U ∧
      ∀ V : aux_sym_6650 D₁.n ℚ_[l], (∀ ω ∈ aux_decl_138 D₁.L ℚ, ∀ g ∈ aux_sym_6952 l (S.C D) k y, ∀ a a₁, aux_sym_5128 D.L g a →
        ad D.L ℚ_[l] a * aux_sym_3042 ℚ_[l] φ = aux_sym_3042 ℚ_[l] φ * ad D₁.L ℚ_[l] a₁ → aux_sym_3042 _ ω *ᵥ a₁ ∈ V) → ∀ b, b ∈ V := by
  obtain ⟨D₁, φ, aux_sym_10448, em, hx, hy, hk⟩ := X.aux_sym_10991.2.2.1 D U y aux_sym_6281
  obtain ⟨k', aux_sym_5336, aux_sym_7635, hk⟩ := hk k aux_sym_10199
  have aux_sym_2211 : Top.U.aux_sym_10518 D₁.L D.L (aux_sym_2902.aux_sym_3395 φ) := of_matrix_ring_hom_lem (Int.castRingHom ℚ) em.2
  have aux_sym_5923 : LinearMap.range (aux_sym_2902.aux_sym_3395 φ).mulVecLin = U := by
    refine le_antisymm ?_ fun x u => ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨d, A, -, p, q, -⟩ := aux_lt_lem_566 x x
      rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 p.ne'), ← map_smul, ← q, mulVecLin_apply, ← aux_eq_lem_11509]
      exact (hx _).2 ⟨A, rfl⟩
    · obtain ⟨d, A, -, p, q, -⟩ := aux_lt_lem_566 x x
      rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 p.ne')]
      obtain ⟨B, r⟩ := (hx A).1 (q ▸ U.smul_mem _ u)
      exact ⟨aux_sym_7755 B, (aux_eq_lem_11509 φ B).symm.trans (r ▸ q)⟩
  have inj : ∀ a, aux_sym_2902.aux_sym_3395 φ *ᵥ a = 0 → a = 0 := LinearMap.ker_eq_bot'.1 ((aux_sym_10448.2 (LinearMap.ker (aux_sym_2902.aux_sym_3395 φ).mulVecLin) fun x z u =>
    (aux_sym_2211.aux_sym_1028 x z).trans ((congrArg _ u).trans (mulVec_zero _))).resolve_right fun z => aux_sym_6281.1.2 (by
      rw [← aux_sym_5923, LinearMap.ker_eq_top.1 z, LinearMap.range_zero]))
  rw [show Lie.aux_sym_833 φ = aux_sym_4062 (aux_sym_2902.aux_sym_3395 φ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm] at hy
  have r1 : aux_sym_4500 D₁ D ⊤ (aux_sym_2902.aux_sym_3395 φ) D₁.y₀ y := ⟨aux_sym_10199.1, fun x _ => ⟨fun x' _ => aux_sym_2211.aux_sym_1028 x x', by
    rw [aux_sym_6328, Matrix.sub_mul, sub_eq_zero] at hy
    rw [← eq_of_matrix_lem_481, mulVec_mulVec, hy, ← mulVec_mulVec]
    exact ((aux_sym_2211.aux_decl_221 ℝ).aux_sym_1028 D₁.y₀ (aux_sym_8218 x)).symm⟩⟩
  obtain ⟨β, aux_sym_8407, r2⟩ := r1.symm ⟨aux_sym_7635.1, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828⟩ fun a _ => inj a
  rw [Submodule.map_top, aux_sym_5923] at r2
  have mt : D₁.aux_decl_364 D₁.y₀ = ⊤ := Submodule.eq_top_iff'.2 fun a => by
    have cs : ∀ b, ∀ c ∈ D.aux_sym_5619 U, ad D.L ℚ (aux_sym_2902.aux_sym_3395 φ *ᵥ b) *ᵥ c = 0 := fun b c u => aux_iff_lem_1823.1 u _ (aux_sym_5923.le ⟨b, rfl⟩)
    obtain ⟨_, ⟨b, u, rfl⟩, c, v, e⟩ := Submodule.mem_sup.1 (aux_le_lem_7911 (V := (D₁.aux_decl_364 D₁.y₀).map (aux_sym_2902.aux_sym_3395 φ).mulVecLin ⊔ D.aux_sym_5619 U) ⟨aux_sym_10199.1,
      fun x p z q => by
        obtain ⟨_, ⟨b, u, rfl⟩, c, v, rfl⟩ := Submodule.mem_sup.1 p
        obtain ⟨_, ⟨b', u', rfl⟩, c', v', rfl⟩ := Submodule.mem_sup.1 q
        rw [aux_sym_5935, add_mulVec, mulVec_add, mulVec_add, mulVecLin_apply, mulVecLin_apply, cs b c' v', aux_eq_lem_10312 c, cs b' c v, neg_zero,
          add_zero, zero_add, ← aux_sym_2211.aux_sym_1028]
        exact Submodule.add_mem_sup ⟨_, (aux_lem_32166 aux_sym_7635.1).2.1 b u b' u', rfl⟩ (aux_iff_lem_1823.2 fun x w => by
          rw [aux_sym_211, aux_iff_lem_1823.1 v x w, aux_iff_lem_1823.1 v' x w, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, add_zero]), by
        rw [aux_eq_lem_6613, aux_lem_7492, ← add_sub_cancel (aux_sym_4062 (aux_sym_2902.aux_sym_3395 φ) *ᵥ D₁.y₀) y]
        refine Submodule.add_mem_sup ⟨_, (aux_lem_32166 aux_sym_7635.1).2.2, rfl⟩ (aux_iff_lem_1689.2 fun x w => ?_)
        rw [← aux_sym_5923, ← Submodule.map_top, aux_lem_7492] at w
        obtain ⟨x, -, rfl⟩ := w
        rw [aux_eq_lem_10312, mulVecLin_apply, mulVec_mulVec, hy, zero_mulVec, neg_zero]⟩ (ex.2.1 (aux_sym_5923.le ⟨a, rfl⟩)))
    rwa [sub_eq_zero.1 (aux_eq_zero_lem_300 D₁.mem (x := a - b) (ext_iff_mulVec.2 fun x => (inj _ (by
      rw [aux_sym_2211.aux_sym_1028, aux_eq_lem_10312, show aux_sym_2902.aux_sym_3395 φ *ᵥ (a - b) = c from (mulVec_sub _ _ _).trans (sub_eq_of_eq_add' e.symm), cs x c v, neg_zero])).trans
        (zero_mulVec x).symm))]
  have aux_sym_5862 : U.map β.mulVecLin = ⊤ := Submodule.eq_top_iff'.2 fun a => ⟨_, aux_sym_5923.le ⟨a, rfl⟩, aux_sym_8407 a trivial⟩
  obtain ⟨ψ, i⟩ := aux_lem_32772 inj ℚ_[l]
  refine ⟨D₁, _, aux_sym_2211, aux_sym_5923, fun V h b => aux_le_lem_10230 (fun ω w g₁ m a₁ s => ?_) (aux_sym_10299 on aux_sym_4002 aux_sym_8421 aux_sym_8942 aux_sym_5381 X.aux_sym_10991.1 X.aux_sym_10991.2.1 aux_sym_6360 aux_sym_10448 (aux_sym_5862 ▸ r2.aux_sym_10867 ex.1) mt aux_sym_7635
    (fun s => (aux_iff_lem_1000.1 ex).2.2 U le_rfl aux_sym_6281.1.2 ex.1 (r2.aux_decl_139 (U' := ⊤) (fun a u z => ?_) (fun _ _ => trivial) s)) b)⟩
  · obtain ⟨u₁, ⟨σ, f, q⟩, t₁⟩ := id m
    obtain ⟨u, p⟩ := (aux_sym_8421 D _ k y aux_sym_10199).2.1 σ fun a v => f a (aux_sym_5336 v)
    obtain ⟨g, t⟩ := aux_exists_lem_238 (l := l) p
    have m' : g ∈ aux_sym_6952 l (S.C D) k y := ⟨u, ⟨σ, fun a v => f a (aux_sym_5336 v), p⟩, t⟩
    obtain ⟨a, s'⟩ := (aux_sym_6360 _ D.L l g ⟨_, D.mem⟩ (aux_lem_3888 m')).1
    obtain ⟨a', s₁, r⟩ := aux_lem_26527 D₁.mem i (aux_lem_21427 m) (by
      rw [aux_eq_lem_2241]; exact (aux_sym_7292.mul t (.const φ)).eq ((aux_sym_7292.const φ).mul t₁) fun j => hk σ u u₁ f p q _ (aux_sym_17 j)) s'
    obtain ⟨c, -, rfl⟩ := ((aux_sym_6360 _ D₁.L l _ ⟨_, D₁.mem⟩ (aux_lem_3888 m)).2 a' s₁).2.1 a₁ s
    rw [mulVec_smul]
    exact V.smul_mem _ (h ω (aux_sym_3892.2 w) g m' a a' s' r)
  · obtain ⟨a, rfl⟩ := aux_sym_5923.ge u
    rw [(aux_sym_8407 a trivial).symm.trans z, map_zero]
end aux_sym_6671.E7
