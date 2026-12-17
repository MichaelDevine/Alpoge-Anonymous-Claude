import Proofs.Polynomial.PolyMatrixDet66

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.LT.A.K
open Matrix aux_sym_6671.L Module Polynomial
open aux_sym_6671.aux_sym_2639 (aux_sym_6650 wt aux_decl_371 aux_sym_9307 AuxNs3201 aux_sym_2728 AuxNs85 auxDef_7431 linearMapDef_126)
open Algebra (adjoin)
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] [CharZero K] {A M N : aux_sym_5046 n K} {V W I h_step_11544 : aux_sym_6650 n K} {a b c s h u v w x y z : aux_sym_3583 n K}
  {J : aux_sym_3583 n ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L)
variable (L I) in
def AuxNs176 : Prop := ∀ x, ∀ y ∈ I, ad L K x *ᵥ y ∈ I
omit [CharZero K] in
theorem aux_iff_lem_794 : x ∈ aux_sym_9307 L V ↔ ∀ y ∈ V, ad L K x *ᵥ y ∈ V := by
  simp only [aux_sym_9307, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, aux_eq_lem_10312 x, neg_mem_iff]
omit [CharZero K] in
theorem aux_iff_lem_1809 : aux_sym_9307 L I = ⊤ ↔ AuxNs176 L I := Submodule.eq_top_iff'.trans (forall_congr' fun _ => aux_iff_lem_794)
omit [CharZero K] in
theorem AuxNs176.r (i : AuxNs176 L I) (m : x ∈ I) (y : aux_sym_3583 n K) : ad L K x *ᵥ y ∈ I := by rw [aux_eq_lem_10312]; exact neg_mem (i y x m)
omit [CharZero K] in
theorem aux_decl_456 (s : Lie.Sub L V) (nd : ∀ x ∈ V, (∀ y ∈ V, aux_sym_5781 L x y = 0) → x = 0) (e : ∀ w ∈ V, ad L K z *ᵥ w ∈ V) :
    ∃ u ∈ V, ∀ w ∈ V, aux_sym_5781 L (z - u) w = 0 ∧ ad L K (z - u) *ᵥ w = 0 := by
  obtain ⟨u, u1, aux_sym_8753⟩ := eq_zero_of_submodule_lem_9 V nd z
  refine ⟨u, u1, fun w d => ⟨aux_sym_8753 w d, nd _ (by rw [aux_sym_6328, sub_mulVec]; exact sub_mem (e w d) (s u u1 w d)) fun x f => ?_⟩⟩
  rw [aux_eq_lem_10312, map_neg, LinearMap.neg_apply, aux_eq_lem_1869, neg_neg]
  exact aux_sym_8753 _ (s w d x f)
variable (L I a) in
def aux_sym_3296 : aux_sym_6650 n K := I ⊓ (adjoin K {ad L K a}).toSubmodule.comap (aux_sym_5248 L K)
include aux_sym_5952
theorem aux_lem_13904 (d : aux_sym_235 A) (e : ∀ μ ν u v, A *ᵥ u = (μ : K) • u → A *ᵥ v = (ν : K) • v →
    M *ᵥ ad L K u *ᵥ v = ad L K (M *ᵥ u) *ᵥ v + ad L K u *ᵥ M *ᵥ v) : ∃ s, M = ad L K s :=
  eq_of_matrix_lem_467 aux_sym_5952 (d (LinearMap.eqLocus (aux_sym_5248 L K ∘ₗ M.mulVecLin) ((LinearMap.mulLeft K M - LinearMap.mulRight K M) ∘ₗ aux_sym_5248 L K))
    fun μ u f => d.ext (M := ad L K (M *ᵥ u)) (N := M * ad L K u - ad L K u * M) fun ν v g => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e μ ν u v f g, add_sub_cancel_right])
theorem rep (d : aux_sym_235 (ad L K s)) (f : K →+ K) : ∃ t, aux_sym_8442 (ad L K s) (ad L K t) f := by
  obtain ⟨M, -, k⟩ := aux_lem_24774 (ad L K s) f
  obtain ⟨t, rfl⟩ := aux_lem_13904 aux_sym_5952 d (M := M) fun μ ν u v g g' => by
    rw [k (μ + ν) _ (by rw [aux_sym_211, g, g', aux_sym_8511, smul_mulVec, mulVec_smul, add_smul]), k μ u g, k ν v g', aux_sym_8511, smul_mulVec,
      mulVec_smul, map_add, add_smul]
  exact ⟨t, k⟩
theorem ne_zero_of_linear_map_lem (d : aux_sym_235 (ad L K s)) (φ : K →ₗ[ℚ] ℚ) :
    ∃ (k : ℤ) (t : aux_sym_3583 n K), k ≠ 0 ∧ aux_decl_371 L t = ⊤ ∧ aux_sym_8442 (ad L K s) (ad L K t) fun μ => k * φ μ := by
  have := (ad L K s).finite_spectrum.to_subtype
  obtain ⟨⟨k, aux_sym_5270⟩, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun μ : spectrum K (ad L K s) => φ μ
  obtain ⟨t, f⟩ := rep aux_sym_5952 d (.mk' (fun μ => k * φ μ) fun _ _ => by rw [map_add, Rat.cast_add, mul_add])
  refine ⟨k, t, nonZeroDivisors.ne_zero aux_sym_5270, Submodule.eq_top_iff'.2 (d _ fun μ v g => ?_), f⟩
  obtain rfl | v0 := eq_or_ne v 0
  · exact zero_mem _
  obtain ⟨i, e⟩ := e ⟨μ, aux_iff_lem_723.2 ⟨v, v0, g⟩⟩
  replace e : (i : ℚ) = k * φ μ := e.trans (zsmul_eq_mul _ _)
  exact aux_lem_1662.2 (aux_mem_lem_1143 (i := i) trivial ((f μ v g).trans (congrArg (· • v) (show (k : K) * φ μ = i by exact_mod_cast e.symm))))
theorem aux_sym_4480 {m : ℕ} (e : Basis (Fin m) K (aux_sym_3583 n K)) (k : ∀ i, ad L K x *ᵥ e i = ad L K y *ᵥ e i) : x = y :=
  aux_injective_lem_139 aux_sym_5952 (ext_iff_mulVec.2 (LinearMap.congr_fun (e.ext (f₁ := aux_sym_8534 L x) (f₂ := aux_sym_8534 L y) k)))
theorem aux_lem_29973 (d : aux_sym_235 (ad L K s)) (k : ∀ t, ad L K t ∈ adjoin K {ad L K s} → aux_sym_5781 L s t = 0) : s = 0 := by
  obtain ⟨m, e, t, f⟩ := d.aux_decl_33
  refine aux_sym_4480 aux_sym_5952 e fun i => ?_
  rw [f, (forall_dual_apply_eq_zero_iff ℚ (t i)).1 fun φ => ?_, aux_eq_zero_lem_1359, zero_smul, zero_mulVec]
  obtain ⟨u, g⟩ := rep aux_sym_5952 d (.mk' (fun μ => φ μ) fun _ _ => by rw [map_add, Rat.cast_add])
  have := congrArg φ ((trace_sum_eq_lem_11 e (t := fun i => φ (t i) • t i) fun i => by
    rw [← mulVec_mulVec, g _ _ (f i), mulVec_smul, f, smul_smul, Rat.smul_def]; rfl).symm.trans ((trace_eq_lem_82 s u).symm.trans (k u (d.aux_sym_208 g))))
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at this
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 this i (Finset.mem_univ i))
theorem aux_mem_lem_1210 (d : aux_sym_235 (ad L K s)) (k : ∀ t, ad L K t ∈ adjoin K {ad L K s} → aux_decl_371 L t = ⊤ → t ∈ W) : s ∈ W := by
  obtain ⟨m, e, t, f⟩ := d.aux_decl_33
  let P : Submodule K (Fin m → K) := (W.map (LinearMap.pi fun i => (aux_sym_8534 L).flip (e i))).comap
    (LinearMap.pi fun i => (LinearMap.proj i : (Fin m → K) →ₗ[K] K).smulRight (e i))
  obtain ⟨u, g, g'⟩ : t ∈ P := Submodule.span_le.2 (by rintro _ ⟨x, g, rfl⟩; exact g) ((aux_sym_4674
    (U := (P.restrictScalars ℚ).comap ((Algebra.linearMap ℚ K).compLeft _))).2 fun φ => by
      obtain ⟨l, u, aux_sym_7933, g, g'⟩ := ne_zero_of_linear_map_lem aux_sym_5952 d φ
      exact ⟨(l : K)⁻¹ • u, W.smul_mem _ (k u (d.aux_sym_208 g') g), funext fun i => show ad L K _ *ᵥ e i = (φ (t i) : K) • e i by
        rw [aux_sym_8511, smul_mulVec, g' _ _ (f i), smul_smul, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 aux_sym_7933)]⟩)
  rwa [aux_sym_4480 aux_sym_5952 e fun i => (f i).trans (congrFun g' i).symm]
theorem aux_decl_305 (d : aux_sym_235 (ad L K s)) : ∃ t, ad L K t ∈ adjoin K {ad L K s} ∧ aux_decl_371 L t = ⊤ ∧ ∀ v, ad L K t *ᵥ v = 0 → ad L K s *ᵥ v = 0 := by
  have := ((ad L K s).finite_spectrum.diff (t := {0})).to_subtype
  obtain ⟨φ, e⟩ := exists_dual_forall_apply_ne_zero (K := ℚ) (fun μ : ↥(spectrum K (ad L K s) \ {0}) => μ.1) fun μ => μ.2.2
  obtain ⟨k, t, aux_sym_5270, f, g⟩ := ne_zero_of_linear_map_lem aux_sym_5952 d φ
  obtain ⟨M, -, l⟩ := aux_lem_24774 (ad L K s) fun μ => μ / (k * φ μ)
  refine ⟨t, d.aux_sym_208 g, f, fun v o => ?_⟩
  rw [d.ext (M := ad L K s) (N := M * ad L K t) fun μ v o => ?_, ← mulVec_mulVec, o, mulVec_zero]
  rw [← mulVec_mulVec, g μ v o, mulVec_smul, l μ v o, o, smul_smul]
  obtain rfl | v0 := eq_or_ne v 0
  · simp
  obtain rfl | m0 := eq_or_ne μ 0
  · simp
  rw [mul_div_cancel₀ _ (mul_ne_zero (Int.cast_ne_zero.2 aux_sym_5270) (Rat.cast_ne_zero.2 (e ⟨μ, aux_iff_lem_723.2 ⟨v, v0, o⟩, m0⟩)))]
theorem aux_mem_lem_1789 [IsAlgClosed K] (b : aux_sym_3583 n K) : ∃ s, ad L K s ∈ adjoin K {ad L K b} ∧ aux_sym_235 (ad L K s) ∧ IsNilpotent (ad L K (b - s)) := by
  obtain ⟨S, s1, s2, l, aux_sym_7098⟩ : ∃ S ∈ adjoin K {ad L K b}, aux_sym_235 S ∧ IsNilpotent (ad L K b - S) := by
    obtain ⟨u, -, t, t1, u1, t2, e⟩ := End.exists_isNilpotent_isSemisimple (f := toLinAlgEquiv' (ad L K b))
    rw [Algebra.adjoin_singleton_eq_range_aeval] at t1
    obtain ⟨f, rfl⟩ := t1
    have k := aeval_algHom_apply toLinAlgEquiv' (ad L K b) f
    exact ⟨_, aeval_mem_adjoin_singleton K _, aux_lem_15505 (k ▸ t2), (IsNilpotent.map_iff toLinAlgEquiv'.injective).1 (by
      rw [map_sub, ← k]; exact (sub_eq_of_eq_add e).symm ▸ u1)⟩
  obtain ⟨N, e⟩ : ∃ N, ad L K b = N + S := ⟨_, (sub_add_cancel _ S).symm⟩
  have c : Commute N S := by
    rw [eq_sub_of_add_eq e.symm]
    exact (Algebra.commute_of_mem_adjoin_singleton_of_commute s1 (.refl _)).sub_left (.refl S)
  rw [e, add_sub_cancel_right] at aux_sym_7098
  have aux_sym_1793 : ∀ (μ : K) v, S *ᵥ v = μ • v → S *ᵥ N *ᵥ v = μ • N *ᵥ v := fun μ v f => by
    rw [mulVec_mulVec, ← c.eq, ← mulVec_mulVec, f, mulVec_smul]
  have k : ∀ (μ ν : K) (i j : ℕ) u v, S *ᵥ u = μ • u → S *ᵥ v = ν • v → N ^ i *ᵥ u = 0 → N ^ j *ᵥ v = 0 →
      (S - (μ + ν) • 1) *ᵥ ad L K u *ᵥ v = 0 := fun μ ν i => by
    obtain ⟨M, m1, aux_sym_1112⟩ := s2.aux_decl_130 (μ + ν)
    have un := mulVec_injective_iff_isUnit.2 ((Algebra.commute_of_mem_adjoin_singleton_of_commute m1 c).symm.isNilpotent_mul_left
      ⟨l, aux_sym_7098⟩).isUnit_one_add
    have aux_sym_5630 := (c.sub_right ((Commute.one_right N).smul_right (μ + ν))).eq
    induction i with
    | zero => exact fun j u v _ _ f _ => by rw [← one_mulVec u, ← pow_zero N, f, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero]
    | succ i ih =>
      intro j u
      induction j with
      | zero => exact fun v _ _ _ f => by rw [← one_mulVec v, ← pow_zero N, f, mulVec_zero, mulVec_zero]
      | succ j ih' =>
        intro v f g f' g'
        have t := aux_sym_211 (L := L) b u v
        rw [e, add_mulVec, add_mulVec, add_mulVec, f, g, aux_sym_5935, aux_sym_8511, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul] at t
        have t' : (S - (μ + ν) • 1) *ᵥ ad L K u *ᵥ v + N *ᵥ ad L K u *ᵥ v = ad L K (N *ᵥ u) *ᵥ v + ad L K u *ᵥ N *ᵥ v := by
          rw [sub_mulVec, smul_mulVec, one_mulVec]; linear_combination (norm := module) t
        refine un ?_
        rw [add_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_mulVec _ N, aux_sym_5630, ← mulVec_mulVec, ← aux_sym_1112, ← mulVec_add, ← mulVec_add, t',
          mulVec_add, ih _ _ v (aux_sym_1793 μ u f) g (by rwa [mulVec_mulVec, ← pow_succ]) g',
          ih' _ f (aux_sym_1793 ν v g) f' (by rwa [mulVec_mulVec, ← pow_succ]), add_zero, mulVec_zero, mulVec_zero]
  obtain ⟨s, rfl⟩ := aux_lem_13904 aux_sym_5952 s2 (M := S) fun μ ν u v f g => by
    have := k μ ν l l u v f g (by rw [aux_sym_7098, zero_mulVec]) (by rw [aux_sym_7098, zero_mulVec])
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at this
    rw [this, f, g, aux_sym_8511, smul_mulVec, mulVec_smul, add_smul]
  exact ⟨s, s1, s2, l, by rw [aux_sym_6328, e, add_sub_cancel_right, aux_sym_7098]⟩

variable (i : AuxNs176 L I)
include i
theorem aux_eq_zero_lem_487 (m : w ∈ I) (e : ∀ y ∈ I, ad L K w *ᵥ y = 0) : w = 0 := aux_eq_zero_lem_1125 aux_sym_5952 fun z => (trace_eq_lem_82 w z).trans
  (isNilpotent_trace_of_isNilpotent ⟨2, ext_iff_mulVec.2 fun v => by
    rw [sq, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e _ (i z _ (i.r m _)), zero_mulVec]⟩).eq_zero
theorem aux_eq_zero_lem_1495 : ∀ w ∈ I, (∀ y ∈ I, aux_sym_5781 L w y = 0) → w = 0 := fun _ m e => aux_eq_zero_lem_487 aux_sym_5952 i m fun y f => aux_eq_zero_lem_1820 (aux_eq_zero_lem_1125 aux_sym_5952 fun z => by
  rw [aux_eq_lem_1869, e _ (i.r f z), neg_zero])
theorem aux_eq_zero_lem_742 (z : aux_sym_3583 n K) : ∃ u ∈ I, ∀ w ∈ I, aux_sym_5781 L (z - u) w = 0 ∧ ad L K (z - u) *ᵥ w = 0 :=
  aux_decl_456 (fun x _ => i x) (aux_eq_zero_lem_1495 aux_sym_5952 i) (i z)
theorem aux_sym_2251 (m : b ∈ I) (e : ad L K s ∈ adjoin K {ad L K b}) : s ∈ I := by
  obtain ⟨u, u1, aux_sym_8753⟩ := aux_eq_zero_lem_742 aux_sym_5952 i s
  rwa [sub_eq_zero.1 (aux_eq_zero_lem_300 aux_sym_5952 (x := s - u) (ext_iff_mulVec.2 fun y => ?_))]
  obtain ⟨v, v1, v2⟩ := aux_eq_zero_lem_742 aux_sym_5952 i y
  rw [← sub_add_cancel y v, zero_mulVec, mulVec_add, (aux_sym_8753 v v1).2, aux_sym_6328, sub_mulVec, aux_eq_zero_lem_175 aux_sym_5952 e (aux_eq_zero_lem_1820 (v2 b m).2),
    aux_eq_zero_lem_1820 (v2 u u1).2, sub_self, add_zero]
variable (d : aux_sym_235 (ad L K a))
include d
theorem aux_eq_zero_lem_1994 (m : s ∈ aux_sym_3296 L I a) (e : ∀ t ∈ aux_sym_3296 L I a, aux_sym_5781 L s t = 0) : s = 0 :=
  aux_lem_29973 aux_sym_5952 (d.aux_decl_157 m.2) fun t f => e t ⟨aux_sym_2251 aux_sym_5952 i m.1 f, aux_mem_lem_1535 m.2 f⟩
variable [IsAlgClosed K] (le : h_step_11544 ≤ I) (aux_sym_9440 : a ∈ h_step_11544)
  (aux_sym_4537 : ∀ b ∈ h_step_11544, (spectrum K (ad L K b)).ncard ≤ (spectrum K (ad L K a)).ncard)
include le aux_sym_9440 aux_sym_4537
theorem aux_sym_216 (m : b ∈ h_step_11544) (e : ad L K a *ᵥ b = 0) : ∃ s ∈ aux_sym_3296 L I a, IsNilpotent (ad L K (b - s)) := by
  obtain ⟨s, s1, s2, aux_sym_7098⟩ := aux_mem_lem_1789 aux_sym_5952 b
  refine ⟨s, ⟨aux_sym_2251 aux_sym_5952 i (le m) s1, ?_⟩, aux_sym_7098⟩
  have aux_sym_6198 := aux_eq_zero_lem_175 aux_sym_5952 s1 (aux_eq_zero_lem_1820 e)
  have st : ∀ μ : K, ∀ v ∈ End.eigenspace (ad L K a).mulVecLin μ, ad L K s *ᵥ v ∈ End.eigenspace (ad L K a).mulVecLin μ :=
    fun μ v f => End.mem_eigenspace_iff.2 (show ad L K a *ᵥ _ = _ by
      rw [aux_sym_211, aux_eq_zero_lem_1820 aux_sym_6198, aux_eq_zero_lem_1359, zero_mulVec, zero_add, show ad L K a *ᵥ v = _ from End.mem_eigenspace_iff.1 f, mulVec_smul])
  let P := {q : K × K | ∃ v, v ≠ 0 ∧ ad L K a *ᵥ v = q.1 • v ∧ ad L K s *ᵥ v = q.2 • v}
  have aux_sym_4494 : P.Finite := ((ad L K a).finite_spectrum.prod (ad L K s).finite_spectrum).subset fun q ⟨v, f, g⟩ =>
    ⟨aux_iff_lem_723.2 ⟨v, f, g.1⟩, aux_iff_lem_723.2 ⟨v, f, g.2⟩⟩
  obtain ⟨τ, t⟩ := (aux_sym_4494.image2 (fun q r => (r.1 - q.1) / (q.2 - r.2)) aux_sym_4494).infinite_compl.nonempty
  have aux_sym_10448 := (aux_lem_22203 aux_sym_5952 (x := a + τ • s) (y := a + τ • b) (by
    simp only [aux_sym_5935, aux_sym_8511, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, aux_sym_6513, e, aux_sym_6198, aux_eq_zero_lem_175 aux_sym_5952 s1 (aux_sym_6513 b), smul_zero,
      add_zero]) (by rw [add_sub_add_left_eq_sub, ← smul_sub, aux_sym_8511]; exact aux_sym_7098.smul τ)).ad
  have inj : Set.InjOn Prod.fst P := Set.injOn_of_ncard_image_eq ((Set.ncard_image_le aux_sym_4494).antisymm ((Set.ncard_le_ncard_of_injOn
    (fun q => q.1 + τ * q.2) (t := spectrum K (ad L K (a + τ • b))) (fun q f => by
      obtain ⟨v, f, g⟩ := f
      rw [mem_spectrum_iff_isRoot_charpoly, aux_sym_10448, ← mem_spectrum_iff_isRoot_charpoly]
      exact aux_iff_lem_723.2 ⟨v, f, by rw [aux_sym_5935, aux_sym_8511, add_mulVec, smul_mulVec, g.1, g.2, add_smul, mul_smul]⟩) (fun q f r g o => by
      have : q.2 = r.2 := by_contra fun z => t ⟨q, f, r, g, (div_eq_iff (sub_ne_zero.2 z)).2 (by linear_combination -o)⟩
      exact Prod.ext (by linear_combination o - τ * this) this) (finite_spectrum _)).trans ((aux_sym_4537 _ (add_mem aux_sym_9440 (h_step_11544.smul_mem τ m))).trans
    (Set.ncard_le_ncard (fun μ f => by
      obtain ⟨w, aux_sym_6643, f⟩ := aux_iff_lem_723.1 f
      obtain ⟨v, g, v0, ν, g'⟩ := aux_ne_zero_lem_544 (st μ) (End.mem_eigenspace_iff.2 f) aux_sym_6643
      exact ⟨(μ, ν), ⟨v, v0, End.mem_eigenspace_iff.1 g, g'⟩, rfl⟩) (aux_sym_4494.image _))))) aux_sym_4494
  refine d.aux_sym_208 (ψ := fun μ => (Function.invFunOn Prod.fst P μ).2) fun μ v f => ?_
  show ad L K s *ᵥ v = (Function.invFunOn Prod.fst P μ).2 • v
  generalize hν : (Function.invFunOn Prod.fst P μ).2 = ν
  have T : ∀ v, (ad L K s - ν • 1) *ᵥ v = ad L K s *ᵥ v - ν • v := fun v => by rw [sub_mulVec, smul_mulVec, one_mulVec]
  refine sub_eq_zero.1 ((T v).symm.trans (by_contra fun z => ?_))
  obtain ⟨_, ⟨u, u1, rfl⟩, u0, ν', g⟩ := aux_ne_zero_lem_544 (A := ad L K s) (W := (End.eigenspace (ad L K a).mulVecLin μ).map
    (ad L K s - ν • 1).mulVecLin) (by
      rintro _ ⟨u, g, rfl⟩
      exact ⟨_, st μ u g, by rw [mulVecLin_apply, mulVecLin_apply, T, T, mulVec_sub, mulVec_smul]⟩) ⟨v, End.mem_eigenspace_iff.2 f, rfl⟩ z
  rw [mulVecLin_apply] at u0 g
  obtain rfl : ν = ν' := hν.symm.trans (congrArg Prod.snd (inj.leftInvOn_invFunOn (x := (μ, ν')) ⟨_, u0,
    by rw [T]; exact End.mem_eigenspace_iff.1 (sub_mem (st μ u u1) (Submodule.smul_mem _ _ u1)), g⟩))
  obtain ⟨M, -, k⟩ := s2.aux_decl_130 ν
  exact u0 (by rw [← k, T, g, sub_self, mulVec_zero])
theorem aux_lem_26208 (st : ∀ y ∈ h_step_11544, ad L K a *ᵥ y ∈ h_step_11544) : ∀ b ∈ h_step_11544 ⊔ aux_sym_3296 L I a, ad L K a *ᵥ b = 0 → ∃ s ∈ aux_sym_3296 L I a,
    IsNilpotent (ad L K (b - s)) ∧ ∀ y ∈ h_step_11544 ⊔ aux_sym_3296 L I a, aux_sym_5781 L y (b - s) = 0 := by
  have ta : ∀ s ∈ aux_sym_3296 L I a, ad L K a *ᵥ s = 0 := fun s m => aux_eq_zero_lem_1820 (aux_eq_zero_lem_175 aux_sym_5952 m.2 (aux_sym_6513 a))
  have c1 : ∀ b ∈ h_step_11544 ⊔ aux_sym_3296 L I a, ad L K a *ᵥ b = 0 → ∃ s ∈ aux_sym_3296 L I a, (b - s ∈ h_step_11544 ⊔ aux_sym_3296 L I a ∧ ad L K a *ᵥ (b - s) = 0) ∧
      IsNilpotent (ad L K (b - s)) := fun b m e => by
    obtain ⟨u, f, t, g, rfl⟩ := Submodule.mem_sup.1 m
    obtain ⟨s, s1, s2⟩ := aux_sym_216 aux_sym_5952 i d le aux_sym_9440 aux_sym_4537 f (by rwa [mulVec_add, ta t g, add_zero] at e)
    exact ⟨s + t, add_mem s1 g, ⟨sub_mem m (Submodule.mem_sup_right (add_mem s1 g)), by rw [mulVec_sub, e, ta _ (add_mem s1 g),
      sub_self]⟩, by rwa [add_sub_add_right_eq_sub]⟩
  have c2 : ∀ x, ad L K a *ᵥ x = 0 → IsNilpotent (ad L K x) → ∀ t ∈ aux_sym_3296 L I a, aux_sym_5781 L t x = 0 := fun x e k t m =>
    aux_eq_zero_lem_2174 (aux_eq_zero_lem_175 aux_sym_5952 m.2 e) k
  intro b m e
  obtain ⟨s, s1, ⟨s2, aux_sym_7098⟩, aux_sym_9858⟩ := c1 b m e
  refine ⟨s, s1, aux_sym_9858, fun y f => ?_⟩
  generalize b - s = x at *
  obtain ⟨M, m1, aux_sym_1112⟩ := d.aux_sym_9828
  have st' : ∀ y ∈ h_step_11544 ⊔ aux_sym_3296 L I a, ad L K a *ᵥ y ∈ h_step_11544 ⊔ aux_sym_3296 L I a := fun y f' => by
    obtain ⟨u, f, t, g, rfl⟩ := Submodule.mem_sup.1 f'
    rw [mulVec_add, ta t g, add_zero]; exact Submodule.mem_sup_left (st u f)
  obtain ⟨t, t1, ⟨t2, aux_sym_9222⟩, aux_sym_8421⟩ := c1 _ (sub_mem f (aux_sym_472 m1 st' _ (st' y f))) (aux_sym_1112 y).1
  rw [← sub_add_cancel y (M *ᵥ ad L K a *ᵥ y), ← sub_add_cancel (y - _) t]
  generalize y - M *ᵥ ad L K a *ᵥ y - t = z at *
  obtain ⟨u, u1, ⟨-, aux_sym_10939⟩, u4⟩ := c1 _ (add_mem t2 s2) (by rw [mulVec_add, aux_sym_9222, aux_sym_7098, add_zero])
  obtain rfl := aux_eq_zero_lem_1994 aux_sym_5952 i d u1 fun v g => by
    have := c2 _ aux_sym_10939 u4 v g
    rwa [map_sub, map_add, c2 z aux_sym_9222 aux_sym_8421 v g, c2 x aux_sym_7098 aux_sym_9858 v g, add_zero, zero_sub, neg_eq_zero, aux_eq_lem_6943] at this
  have := aux_eq_zero_lem_2174 (aux_sym_6513 _) u4
  simp only [sub_zero, map_add, LinearMap.add_apply, aux_eq_zero_lem_2174 (aux_sym_6513 _) aux_sym_8421, aux_eq_zero_lem_2174 (aux_sym_6513 _) aux_sym_9858, aux_eq_lem_6943 x z, (aux_sym_1112 y).2, aux_eq_lem_1869, aux_sym_7098,
    c2 x aux_sym_7098 aux_sym_9858 t t1, map_zero] at this ⊢
  linear_combination this / 2

end aux_sym_6671.LT.A.K
