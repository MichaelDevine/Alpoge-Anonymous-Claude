import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq20
set_option autoImplicit false

namespace AuxNs5267.aux_sym_9203.AuxNs1424
open AuxNs5267.aux_sym_2504 hiding aux_sym_7723 aux_sym_7879 aux_sym_22 auxDef_229 auxDef_13107 auxDef_10206 traceFinrankEventuallyDef auxDef_11956 aux_sym_8606 aux_sym_4569 auxDef_10322 auxDef_7877 auxDef_663 AuxNs4361 AuxNs251 algHomProdDef_2 auxDef_5524 auxDef_8442
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter Submodule
noncomputable section
section
variable {K L : Type} [Field K] [Field L] (α : K →+* L)
theorem aux_eq_lem_16105 (a b : L) : traceRingHomDef α (a + b) = traceRingHomDef α a + traceRingHomDef α b := by
  letI := α.toAlgebra
  exact (Algebra.trace K L).map_add a b
theorem aux_eq_lem_15291 (c : K) (a : L) : traceRingHomDef α (α c * a) = c * traceRingHomDef α a := by
  letI := α.toAlgebra
  exact (congrArg (Algebra.trace K L) (Algebra.smul_def c a).symm).trans ((Algebra.trace K L).map_smul c a)
theorem eventually_eq_lem_50 {W : aux_sym_7879 𝕜} (r : aux_sym_22 W) [Algebra 𝕜 K] [aux_sym_7723 𝕜 K] [Algebra 𝕜 L] [aux_sym_7723 𝕜 L]
    (c : ∀ q, α (algebraMap 𝕜 K q) = algebraMap 𝕜 L q) {g : L} (h : traceRingHomDef α g ≠ 0) : ∀ᶠ p in aux_sym_8188, ∃ β, aux_sym_1872 (W K p) (W L p) α β ∧
    ∀ a ∈ W L p, traceRingHomDef α a ∈ W K p ∧ traceRingHomDef β (aux_sym_4713 _ a) = aux_sym_4713 _ (traceRingHomDef α a) := by
  letI := α.toAlgebra
  haveI : IsScalarTower 𝕜 K L := .of_algebraMap_eq fun q => (c q).symm
  have fd : FiniteDimensional K L := by
    by_contra n
    exact h (LinearMap.congr_fun (Algebra.trace_eq_zero_of_not_exists_basis K fun ⟨_, ⟨b⟩⟩ => n (Module.Finite.of_basis b)) g)
  filter_upwards [(aux_sym_6815 W r K L).1 fd, r.map K L ⟨α, c⟩] with p h1 h2
  obtain ⟨β, e⟩ := exists_of_ring_hom_comap_lem_2 α h2
  exact ⟨β, e, (@h1 ⟨β, e⟩).2⟩
end

variable (W : aux_sym_7879 𝕜) {ν : AuxStruct196} {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra 𝕜 Ω] [Algebra 𝕜 Y] [Algebra 𝕜 R]
  [Algebra Ω R] [Algebra Y R] (S : aux_sym_2788 ν Ω Y R)
structure aux_sym_6687 (p : ℕ) [aux_sym_9773 (W Ω p) (W R p)] (S' : aux_sym_2788 ν (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W Y p)) (aux_sym_5292 (W R p))) : Prop where
  y : S'.y = aux_sym_4713 _ ∘ S.y
  x : S'.x = aux_sym_4713 _ ∘ S.x
  φ : ∀ a, S'.φ (aux_sym_4713 _ a) = aux_sym_4713 _ (S.φ a)
  lam : S'.lam = aux_sym_4713 _ S.lam ∧ aux_sym_4713 (W R p) S.lam ≠ 0
  τ : ∀ g ∈ W R p, S'.τ (aux_sym_4713 _ g) = aux_sym_4713 _ (S.τ g)
variable (ν Ω Y R) in
abbrev AuxStruct153 := ∀ (p : ℕ) [aux_sym_9773 (W Ω p) (W R p)] [aux_sym_9773 (W Y p) (W R p)], aux_sym_2788 ν (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W Y p)) (aux_sym_5292 (W R p)) →
  Submodule (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p))
def G (U : Submodule Ω R) (f : AuxStruct153 W ν Ω Y R) : Prop :=
  U.FG ∧ ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W Ω p) (W R p)] [aux_sym_9773 (W Y p) (W R p)] S', aux_sym_6687 W S p S' → f p S' = aux_sym_2528 _ _ U
variable {W S} {U U' : Submodule Ω R} {f f' : AuxStruct153 W ν Ω Y R}
theorem G.le (h : G W S U f) (h' : G W S U' f') (l : U ≤ U') :
    ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W Ω p) (W R p)] [aux_sym_9773 (W Y p) (W R p)] S', aux_sym_6687 W S p S' → f p S' ≤ f' p S' := by
  filter_upwards [h.2, h'.2] with p a b _ _ S' d
  rw [a S' d, b S' d]; exact aux_le_lem_2151 l
variable [aux_sym_7723 𝕜 Ω] [aux_sym_7723 𝕜 R] [IsScalarTower 𝕜 Ω R] (aux_sym_6199 : auxDef_10206 𝕜) (r : aux_sym_22 W)
include aux_sym_6199 r
theorem of_eventually_lem_4 {s : Set R} (n : s.Finite)
    (h : ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W Ω p) (W R p)] [aux_sym_9773 (W Y p) (W R p)] S', aux_sym_6687 W S p S' → f p S' = span _ (aux_sym_4713 _ '' s)) : G W S (span Ω s) f := by
  refine ⟨fg_span n, ?_⟩
  filter_upwards [h, (aux_sym_6199 W r Ω R).2.2.1 s n] with p a b _ _ S' d
  rw [a S' d, b.1]
theorem aux_lem_10755 (h : G W S U f) (h' : G W S U' f') : G W S (U * U') fun p _ _ S' => f p S' * f' p S' := by
  refine ⟨h.1.mul h'.1, ?_⟩
  filter_upwards [h.2, h'.2, ((aux_sym_6199 W r Ω R).2.2.2 U U' h.1 h'.1).1] with p a b c _ _ S' d
  rw [a S' d, b S' d, c.1]
theorem aux_lem_12577 (h : G W S U f) (h' : G W S U' f') : G W S (U ⊔ U') fun p _ _ S' => f p S' ⊔ f' p S' := by
  refine ⟨h.1.sup h'.1, ?_⟩
  filter_upwards [h.2, h'.2, ((aux_sym_6199 W r Ω R).2.2.2 U U' h.1 h'.1).1] with p a b c _ _ S' d
  rw [a S' d, b S' d, c.2.1]
theorem aux_lem_12032 (h : G W S U f) (n : ℕ) : G W S (U ^ n) fun p _ _ S' => f p S' ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, one_eq_span]
    exact of_eventually_lem_4 aux_sym_6199 r (Set.finite_singleton 1) (.of_forall fun p _ _ S' _ => by rw [pow_zero, one_eq_span, Set.image_singleton, aux_eq_lem_8509])
  | succ n ih => simpa only [pow_succ] using aux_lem_10755 aux_sym_6199 r ih h
theorem aux_lem_31249 (h : G W S U f) (a : ℕ) : G W S (U.map (S.T a)) fun p _ _ S' => (f p S').map (S'.T a) := by
  obtain ⟨s, n, rfl⟩ := fg_def.1 h.1
  rw [map_span]
  refine of_eventually_lem_4 aux_sym_6199 r (n.image _) ?_
  filter_upwards [h.2, (aux_sym_6199 W r Ω R).2.2.1 s n, (eventually_all_finite n).2 fun g _ => r.mem R g] with p b c m _ _ S' d
  rw [b S' d, c.1, map_span, Set.image_image, Set.image_image]
  refine congrArg _ (Set.image_congr fun g k => ?_)
  have i := aux_mem_lem_711 d.lam.2
  show S'.τ (S'.lam⁻¹ ^ a * aux_sym_4713 _ g) = aux_sym_4713 _ (S.τ (S.lam⁻¹ ^ a * g))
  rw [d.lam.1, ← aux_eq_lem_12961 d.lam.2, ← aux_eq_lem_10324 i, ← aux_eq_lem_8291 (pow_mem i a) (m g k), d.τ _ (mul_mem (pow_mem i a) (m g k))]
variable (S)
theorem aux_lem_30584 : G W S S.V fun _ _ _ S' => S'.V :=
  of_eventually_lem_4 aux_sym_6199 r (Set.finite_range _) (.of_forall fun p _ _ S' d => by rw [aux_sym_2788.V, d.x, Set.range_comp])
theorem aux_lem_24042 (n : ℕ) : G W S (S.V ^ n) fun _ _ _ S' => S'.V ^ n := aux_lem_12032 aux_sym_6199 r (aux_lem_30584 S aux_sym_6199 r) n
theorem aux_lem_25521 : G W S S.P fun _ _ _ S' => S'.P :=
  of_eventually_lem_4 aux_sym_6199 r ((Set.finite_range _).insert 1) (.of_forall fun p _ _ S' d => by
    rw [aux_sym_2788.P, d.y, Set.image_insert_eq, aux_eq_lem_8509, ← Set.range_comp]
    exact congrArg (fun u => span _ (insert 1 (Set.range u))) (funext fun i => alg_hom_eq_lem_127 _))
theorem aux_lem_1936 : G W S S.aux_sym_8538 fun _ _ _ S' => S'.aux_sym_8538 := by
  refine of_eventually_lem_4 aux_sym_6199 r (Set.finite_range _) ?_
  filter_upwards [eventually_all.2 fun i => r.mem R (S.φ (S.x i))] with p m _ _ S' d
  rw [aux_sym_2788.aux_sym_8538, ← Set.range_comp]
  refine congrArg (fun u => span _ (Set.range u)) (funext fun i => ?_)
  rw [d.x, d.lam.1, Function.comp_apply, Function.comp_apply, d.φ, aux_eq_lem_8291 (aux_mem_lem_1476 d.lam.2) (m i)]
theorem aux_lem_11462 (n : ℕ) : ∀ a, G W S (S.E n a) fun _ _ _ S' => S'.E n a := by
  induction n with
  | zero => exact fun a => aux_lem_24042 S aux_sym_6199 r _
  | succ n ih => exact fun a => aux_lem_12577 aux_sym_6199 r (aux_lem_24042 S aux_sym_6199 r _) (aux_lem_31249 aux_sym_6199 r (ih _) a)

end
end AuxNs5267.aux_sym_9203.AuxNs1424
namespace AuxNs5267.aux_sym_9203
open AuxNs5267.aux_sym_2504 hiding aux_sym_7723 aux_sym_7879 aux_sym_22 auxDef_229 auxDef_13107 auxDef_10206 traceFinrankEventuallyDef auxDef_11956 aux_sym_8606 aux_sym_4569 auxDef_10322 auxDef_7877 auxDef_663 AuxNs4361 AuxNs251 algHomProdDef_2 auxDef_5524 auxDef_8442
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open AuxNs1424 Filter Submodule
theorem aux_sym_1704 (aux_sym_6199 : auxDef_10206 𝕜) : auxDef_11956 𝕜 := fun W r ν a n e Ω Y R _ _ _ _ _ _ _ _ _ _ _ _ S ok aux_sym_4002 => by
  haveI := aux_lem_17346 (𝕜 := 𝕜)
  obtain ⟨t₁, t₂, t₃⟩ := ok.tow
  haveI : IsScalarTower 𝕜 Ω R := .of_algebraMap_eq fun q => by
    rw [IsScalarTower.algebraMap_apply 𝕜 Y R, IsScalarTower.algebraMap_apply 𝕜 Ω Y, ← IsScalarTower.algebraMap_apply Ω Y R]
  obtain ⟨⟨D₁, f₁⟩, ⟨D₂, f₂⟩, D, f₃, aux_sym_3336, hτ⟩ := ok.fr
  obtain ⟨g₀, aux_sym_6713⟩ : ∃ g, S.τ g ≠ 0 := by_contra fun k => ok.aux_sym_5331.2.1 (LinearMap.ext fun g => by_contra fun z => k ⟨g, z⟩)
  obtain ⟨Δ, d1, d2, d3⟩ := aux_sym_4002.del
  have fd : FiniteDimensional Y R := ⟨fg_def.2 ⟨_, Set.finite_range _, ok.bas.2.1⟩⟩
  have V := aux_lem_24042 S aux_sym_6199 r
  have c := Set.finite_le_nat ν.c
  filter_upwards [(aux_sym_6815 W r Ω Ω).2 _ _ _ f₁, (aux_sym_6815 W r Y Y).2 _ _ _ f₂, (aux_sym_6815 W r R R).2 _ _ _ f₃,
    eventually_eq_lem_50 (S.φ : R →+* R) r (S.φ.restrictScalars 𝕜).commutes (hτ g₀ ▸ aux_sym_6713),
    eventually_ne_zero_lem_12 r aux_sym_3336, eventually_ne_zero_lem_12 r ok.aux_sym_5331.1, eventually_ne_zero_lem_12 r aux_sym_6713, r.mem R g₀, eventually_ne_zero_lem_12 r d2, eventually_all.2 fun b => r.mem R (S.φ (S.z b)),
    (aux_sym_6199 W r 𝕜 R).2.2.1 _ (Set.finite_range S.x), (aux_sym_6199 W r Ω Y).2.2.1 _ (Set.finite_range S.y),
    (aux_sym_6199 W r Y R).2.2.1 _ (Set.finite_range S.m), r.ind Y R _ _ ok.bas.1, (aux_sym_6815 W r Y R).1 fd, (V ν.d).2,
    (V _).le (aux_lem_10755 aux_sym_6199 r (aux_lem_25521 S aux_sym_6199 r) (V _)) ok.int.1,
    (eventually_all_finite c).2 fun j _ => (V j).2.and (aux_lem_12032 aux_sym_6199 r (aux_lem_25521 S aux_sym_6199 r) j).2,
    (aux_lem_1936 S aux_sym_6199 r).le (V _) ok.aux_sym_5331.2.2.1, (V _).le (aux_lem_10755 aux_sym_6199 r (aux_lem_1936 S aux_sym_6199 r) (V _)) ok.aux_sym_5331.2.2.2,
    (eventually_all_finite c).2 fun j k => (aux_lem_31249 aux_sym_6199 r (aux_lem_10755 aux_sym_6199 r (V _) (aux_lem_11462 S aux_sym_6199 r n a)) _).le
      (aux_lem_10755 aux_sym_6199 r (V j) (aux_lem_11462 S aux_sym_6199 r n a)) (aux_sym_4002.aux_sym_472 j k), (V e).2, (V (e + a - (ν.κ + 1))).2, (aux_lem_11462 S aux_sym_6199 r n a).2]
    with p h1 h2 h3 h4 algHomSumDef_3 ul aux_sym_10248 aux_sym_9945 h_step_4430 aux_sym_7331 aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236 aux_sym_4183 v1 v2 v3 aux_sym_5719 aux_sym_3314 v6 h_step_35123 h_step_5270 h_step_12548 _ _ _ _ _ _
  obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := h4
  obtain ⟨D', f', d'⟩ := h3
  have cm : ∀ x, β (algebraMap (aux_sym_5292 (W Ω p)) _ x) = algebraMap _ _ x := fun x => by
    obtain ⟨x, -, rfl⟩ := aux_lem_27184 x
    rw [alg_hom_eq_lem_127, aux_sym_8407.2]; exact congrArg _ (S.φ.commutes x)
  let S' : aux_sym_2788 ν (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W Y p)) (aux_sym_5292 (W R p)) := ⟨aux_sym_4713 _ ∘ S.t, aux_sym_4713 _ ∘ S.y, aux_sym_4713 _ ∘ S.x, aux_sym_4713 _ ∘ S.m, ⟨β, cm⟩, aux_sym_4713 _ S.lam,
    ⟨⟨fun g => traceRingHomDef β (g / aux_sym_4713 _ (aux_sym_211 D (S.φ ∘ S.z))), fun x y => by rw [add_div, aux_eq_lem_16105]⟩, fun x g => by
      show traceRingHomDef β (x • g / _) = x • traceRingHomDef β (g / _)
      rw [Algebra.smul_def, Algebra.smul_def, mul_div_assoc, ← aux_eq_lem_15291, cm]⟩⟩
  have d : aux_sym_6687 W S p S' := ⟨rfl, rfl, aux_sym_8407.2, ⟨rfl, ul⟩, fun g m => by
    show traceRingHomDef β (_ / _) = _
    rw [hτ, div_eq_mul_inv, div_eq_mul_inv, ← aux_eq_lem_12961 algHomSumDef_3, ← aux_eq_lem_8291 m (aux_mem_lem_711 algHomSumDef_3), (aux_sym_6691 _ (mul_mem m (aux_mem_lem_711 algHomSumDef_3))).2]⟩
  have e2 : Sum.elim (algebraMap (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W Y p)) ∘ S'.t) S'.y = aux_sym_4713 _ ∘ Sum.elim (algebraMap Ω Y ∘ S.t) S.y :=
    funext fun i => by cases i; exacts [alg_hom_eq_lem_127 _, rfl]
  have aux_sym_7858 : S'.z = aux_sym_4713 _ ∘ S.z := by rw [aux_sym_2788.z, e2]; exact funext fun i => alg_hom_eq_lem_127 _
  have h_step_38518 : aux_sym_211 D' (S'.φ ∘ S'.z) = aux_sym_4713 _ (aux_sym_211 D (S.φ ∘ S.z)) := by
    rw [aux_sym_211, aux_sym_211, det_eq_of_matrix_lem_46 (Matrix.of fun i j => D i ((S.φ ∘ S.z) j)) fun i j => (d' i _ (aux_sym_7331 j)).1, aux_sym_7858]
    exact congrArg Matrix.det (Matrix.ext fun i j => (congrArg (D' i) (d.φ _)).trans (d' i _ (aux_sym_7331 j)).2)
  have aux_sym_4565 := fun U x => ((aux_sym_6199 W r Ω R).2.1 p U x).1
  refine ⟨S', ⟨⟨aux_sym_8097 ok.tow.1, aux_sym_8097 ok.tow.2.1, aux_sym_8097 ok.tow.2.2⟩, ok.two, ⟨h1.imp fun _ h => h.1, ?_, D', ?_, ?_, fun g => ?_⟩, ?_, ?_,
    ⟨aux_sym_9236, ?_, fun l => ?_⟩, ⟨v2 S' d, fun j k g m => ?_⟩, ul, fun z => aux_sym_10248 ?_, aux_sym_5719 S' d, aux_sym_3314 S' d⟩,
    ⟨aux_sym_4002.le, fun j k => v6 j k S' d, aux_sym_4713 _ Δ, ?_, h_step_4430, fun g m => ?_⟩, rfl, rfl, rfl, h_step_12548 S' d⟩
  · rw [e2]; exact h2.imp fun _ h => h.1
  · rw [aux_sym_7858]; exact f'
  · rw [h_step_38518]; exact algHomSumDef_3
  · rw [h_step_38518]; rfl
  · rw [d.x, Set.range_comp (aux_sym_4713 _), ← aux_sym_5336.1]
    rintro _ (rfl | ⟨i, rfl⟩)
    · rw [← aux_eq_lem_8509]; exact mem_of_submodule_lem_3 (ok.lin (.inl rfl))
    · rw [d.y, Function.comp_apply, Function.comp_apply, alg_hom_eq_lem_127]; exact mem_of_submodule_lem_3 (ok.lin (.inr ⟨i, rfl⟩))
  · rw [d.y, Set.range_comp]; exact aux_sym_5555.2 ok.top
  · show span _ (Set.range (aux_sym_4713 _ ∘ S.m)) = ⊤
    rw [Set.range_comp, ← aux_sym_3657.1, ok.bas.2.1, aux_eq_lem_9487]
  · exact (v1 S' d).ge (mem_of_submodule_lem_3 (ok.bas.2.2 l))
  · obtain ⟨g, m1, aux_sym_1112, rfl⟩ := aux_sym_4565 _ _ (((v3 j k).1 S' d).le m)
    rw [(aux_sym_4183.2 g aux_sym_1112).2, alg_hom_eq_lem_127]
    exact ((v3 j k).2 S' d).ge (mem_of_submodule_lem_3 (ok.int.2 j k g m1))
  · rw [← d.τ _ aux_sym_9945, z, LinearMap.zero_apply]
  · exact (h_step_35123 S' d).ge (mem_of_submodule_lem_3 d1)
  · obtain ⟨g, m1, aux_sym_1112, rfl⟩ := aux_sym_4565 _ _ ((h_step_12548 S' d).le m)
    rw [← aux_eq_lem_8291 (aux_mem_lem_1476 h_step_4430) aux_sym_1112]
    exact (h_step_5270 S' d).ge (mem_of_submodule_lem_3 (d3 g m1))
end AuxNs5267.aux_sym_9203
