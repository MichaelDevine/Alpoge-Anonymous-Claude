import Mathlib
import Proofs.Matrix.MatrixFinrankSubmoduleDefs4
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199
open Matrix
open _root_.aux_sym_6671.Lie (aux_sym_1028)

section
variable {n : ℕ} (L : MatrixSumStruct n) (R : Type) [CommRing R]

theorem aux_eq_lem_13817 (x x' : aux_sym_3583 n R) : ad L R (x + x') = ad L R x + ad L R x' := by
  simp only [ad, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem aux_eq_lem_326 (a : R) (x : aux_sym_3583 n R) : ad L R (a • x) = a • ad L R x := by
  simp only [ad, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem sum_eq_lem_240 (x : aux_sym_3583 n R) (k j : Fin n) : ad L R x k j = ∑ i, x i * (L.c i k j : R) := by
  simp [ad, Matrix.sum_apply]

theorem sum_lem_169 (i j : Fin n) : (L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
    (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R) =
    ∑ k, (L.c i k j : R) • (L.c k).map (Int.cast : ℤ → R) := by
  ext a b
  have h := congrFun (congrFun (L.jac i j) a) b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h'
  exact h'

theorem sum_lem_138 (x x' : aux_sym_3583 n R) : ad L R x * ad L R x' =
    ∑ i, ∑ j, (x i * x' j) • ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)) := by
  unfold ad
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]

theorem aux_eq_lem_7636 (x x' : aux_sym_3583 n R) : ad L R (ad L R x *ᵥ x') = ad L R x * ad L R x' - ad L R x' * ad L R x := by
  have e2 : ad L R x' * ad L R x = ∑ i, ∑ j, (x i * x' j) • ((L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R)) := by
    rw [sum_lem_138, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (x' j)]
  have aux_sym_6589 : ∀ k, (ad L R x *ᵥ x') k = ∑ i, ∑ j, x i * x' j * (L.c i k j : R) := by
    intro k
    simp only [Matrix.mulVec, dotProduct, sum_eq_lem_240, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [sum_lem_138, e2, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← smul_sub, sum_lem_169, Finset.smul_sum, smul_smul]
  have hd : ∀ v : aux_sym_3583 n R, ad L R v = ∑ k, v k • (L.c k).map (Int.cast : ℤ → R) := fun v => rfl
  rw [hd (ad L R x *ᵥ x')]
  simp only [aux_sym_6589, Finset.sum_smul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm)

theorem trace_eq_lem_67 (x x' : aux_sym_3583 n R) : x ⬝ᵥ aux_sym_9261 L R *ᵥ x' = (ad L R x * ad L R x').trace := by
  have ht : ∀ i j, ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace =
      (((L.c i * L.c j).trace : ℤ) : R) := by
    intro i j
    simp [Matrix.trace, Matrix.mul_apply]
  rw [sum_lem_138]
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ht]
  simp only [aux_sym_9261, Matrix.of_apply]
  ring

theorem aux_eq_lem_9209 (x x' : aux_sym_3583 n R) : x ⬝ᵥ aux_sym_9261 L R *ᵥ x' = x' ⬝ᵥ aux_sym_9261 L R *ᵥ x := by
  rw [trace_eq_lem_67, trace_eq_lem_67, Matrix.trace_mul_comm]

theorem aux_eq_lem_932 (x b c : aux_sym_3583 n R) : x ⬝ᵥ aux_sym_9261 L R *ᵥ (ad L R b *ᵥ c) = (ad L R x *ᵥ b) ⬝ᵥ aux_sym_9261 L R *ᵥ c := by
  rw [trace_eq_lem_67, trace_eq_lem_67, aux_eq_lem_7636, aux_eq_lem_7636]
  simp only [mul_sub, sub_mul, Matrix.trace_sub, ← mul_assoc]
  rw [Matrix.trace_mul_cycle (ad L R x) (ad L R c) (ad L R b)]
end

theorem aux_eq_lem_986 {n : ℕ} (L' : MatrixSumStruct n) (v x x' : aux_sym_3583 n ℚ) : v ⬝ᵥ aux_sym_9261 L' ℚ *ᵥ (x + x') = v ⬝ᵥ aux_sym_9261 L' ℚ *ᵥ x + v ⬝ᵥ aux_sym_9261 L' ℚ *ᵥ x' := by
  rw [Matrix.mulVec_add, dotProduct_add]

theorem aux_eq_lem_4405 {n : ℕ} (p q r : ℤ) (aux_sym_8407 aux_sym_6691 aux_sym_5404 : aux_sym_3583 n ℤ) :
    aux_sym_7755 (p • aux_sym_8407 + q • aux_sym_6691 + r • aux_sym_5404) = (p : ℚ) • aux_sym_7755 aux_sym_8407 + (q : ℚ) • aux_sym_7755 aux_sym_6691 + (r : ℚ) • aux_sym_7755 aux_sym_5404 := by
  ext i
  simp [aux_sym_7755]

theorem aux_lem_23209 (D : AuxStruct54) (Z E U : aux_sym_5898 D.n) (N N' N'' : ℕ)
    (aux_sym_9003 : ∀ a ∈ Z, ∀ b ∈ E, a ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ b = 0) (aux_sym_6212 : ∀ a ∈ Z, ∀ b ∈ U, a ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ b = 0)
    (aux_sym_2337 : ∀ a ∈ E, ∀ b ∈ U, a ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ b = 0)
    (aux_sym_5944 : D.AuxNs313 Z N) (hE : D.AuxNs313 E N') (hU : D.AuxNs313 U N'') : D.AuxNs313 (Z ⊔ E ⊔ U) (N * N' * N'') := by
  obtain ⟨p1, f1⟩ := aux_sym_5944
  obtain ⟨p2, f2⟩ := hE
  obtain ⟨aux_sym_838, aux_sym_2616⟩ := hU
  have s1 : ∀ a ∈ E, ∀ b ∈ Z, a ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ b = 0 := fun a ha b hb => by rw [aux_eq_lem_9209]; exact aux_sym_9003 b hb a ha
  have s2 : ∀ a ∈ U, ∀ b ∈ Z, a ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ b = 0 := fun a ha b hb => by rw [aux_eq_lem_9209]; exact aux_sym_6212 b hb a ha
  have aux_sym_7098 : ∀ a ∈ U, ∀ b ∈ E, a ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ b = 0 := fun a ha b hb => by rw [aux_eq_lem_9209]; exact aux_sym_2337 b hb a ha
  refine ⟨Nat.mul_pos (Nat.mul_pos p1 p2) aux_sym_838, fun a => ?_⟩
  obtain ⟨aux_sym_8407, m1, aux_sym_5336⟩ := f1 a
  obtain ⟨aux_sym_6691, aux_sym_1112, aux_sym_5555⟩ := f2 a
  obtain ⟨aux_sym_5404, aux_sym_9946, aux_sym_3657⟩ := aux_sym_2616 a
  refine ⟨((N' * N'' : ℕ) : ℤ) • aux_sym_8407 + ((N * N'' : ℕ) : ℤ) • aux_sym_6691 + ((N * N' : ℕ) : ℤ) • aux_sym_5404, ?_, ?_⟩
  · rw [aux_eq_lem_4405]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_left m1)))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_right aux_sym_1112))))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right aux_sym_9946))
  · intro x hx
    obtain ⟨y, hy, aux_sym_8594, hxu, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨xz, hxz, aux_sym_4502, hxe, rfl⟩ := Submodule.mem_sup.mp hy
    rw [aux_eq_lem_4405, aux_eq_lem_986, aux_eq_lem_986]
    have hz : (((N * N' * N'' : ℕ) : ℚ) • aux_sym_7755 a - ((((N' * N'' : ℕ) : ℤ) : ℚ) • aux_sym_7755 aux_sym_8407 + (((N * N'' : ℕ) : ℤ) : ℚ) • aux_sym_7755 aux_sym_6691 +
        (((N * N' : ℕ) : ℤ) : ℚ) • aux_sym_7755 aux_sym_5404)) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ xz = 0 := by
      have h1 := aux_sym_5336 xz hxz
      have h2 := s1 _ aux_sym_1112 _ hxz
      have h3 := s2 _ aux_sym_9946 _ hxz
      simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
      rw [h2, h3]
      push_cast
      linear_combination ((N' : ℚ) * N'') * h1
    have he : (((N * N' * N'' : ℕ) : ℚ) • aux_sym_7755 a - ((((N' * N'' : ℕ) : ℤ) : ℚ) • aux_sym_7755 aux_sym_8407 + (((N * N'' : ℕ) : ℤ) : ℚ) • aux_sym_7755 aux_sym_6691 +
        (((N * N' : ℕ) : ℤ) : ℚ) • aux_sym_7755 aux_sym_5404)) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ aux_sym_4502 = 0 := by
      have h1 := aux_sym_5555 aux_sym_4502 hxe
      have h2 := aux_sym_9003 _ m1 _ hxe
      have h3 := aux_sym_7098 _ aux_sym_9946 _ hxe
      simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
      rw [h2, h3]
      push_cast
      linear_combination ((N : ℚ) * N'') * h1
    have hu : (((N * N' * N'' : ℕ) : ℚ) • aux_sym_7755 a - ((((N' * N'' : ℕ) : ℤ) : ℚ) • aux_sym_7755 aux_sym_8407 + (((N * N'' : ℕ) : ℤ) : ℚ) • aux_sym_7755 aux_sym_6691 +
        (((N * N' : ℕ) : ℤ) : ℚ) • aux_sym_7755 aux_sym_5404)) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ aux_sym_8594 = 0 := by
      have h1 := aux_sym_3657 aux_sym_8594 hxu
      have h2 := aux_sym_6212 _ m1 _ hxu
      have h3 := aux_sym_2337 _ aux_sym_1112 _ hxu
      simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
      rw [h2, h3]
      push_cast
      linear_combination ((N : ℚ) * N') * h1
    rw [hz, he, hu, add_zero, add_zero]

section
variable {n : ℕ}

def linearMapDef_35 (n : ℕ) : aux_sym_3583 n ℚ →ₗ[ℚ] aux_sym_3583 n ℝ where
  toFun := aux_sym_8218
  map_add' x x' := by ext i; simp [aux_sym_8218]
  map_smul' a x := by ext i; simp [aux_sym_8218, Rat.smul_def]

theorem aux_eq_lem_13428 (x : aux_sym_3583 n ℚ) : linearMapDef_35 n x = aux_sym_8218 x := rfl

theorem alg_hom_eq_lem_162 (x : aux_sym_3583 n ℚ) : aux_sym_8218 x = algebraMap ℚ ℝ ∘ x := by
  funext i
  simp [aux_sym_8218]

theorem submodule_eq_lem_44 (s : Set (aux_sym_3583 n ℚ)) : aux_sym_4713 (Submodule.span ℚ s) = Submodule.span ℝ (aux_sym_8218 '' s) := by
  unfold aux_sym_4713
  have h1 : (aux_sym_8218 '' (Submodule.span ℚ s : Set (aux_sym_3583 n ℚ))) = ((Submodule.span ℚ (linearMapDef_35 n '' s) : Submodule ℚ (aux_sym_3583 n ℝ)) : Set (aux_sym_3583 n ℝ)) := by
    rw [← Submodule.map_span]
    rfl
  rw [h1, Submodule.span_span_of_tower]
  try rfl

theorem finrank_eq_lem_22 (W : aux_sym_5898 n) : Module.finrank ℝ (aux_sym_4713 W) = Module.finrank ℚ W := by
  let b := Module.finBasis ℚ W
  let v : Fin (Module.finrank ℚ W) → aux_sym_3583 n ℚ := fun i => (b i : aux_sym_3583 n ℚ)
  have aux_sym_6589 : LinearIndependent ℚ v := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hv' : LinearIndependent ℝ (fun i => algebraMap ℚ ℝ ∘ v i) := linearIndependent_algebraMap_comp_iff.mpr aux_sym_6589
  have hW : Submodule.span ℚ (Set.range v) = W := by
    have : Set.range v = W.subtype '' Set.range b := by
      rw [← Set.range_comp]
      rfl
    rw [this, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  have hr : aux_sym_4713 W = Submodule.span ℝ (Set.range fun i => algebraMap ℚ ℝ ∘ v i) := by
    conv_lhs => rw [← hW]
    rw [submodule_eq_lem_44, ← Set.range_comp]
    congr 1
  rw [hr, finrank_span_eq_card hv', Fintype.card_fin]

theorem aux_le_lem_5984 {A B : aux_sym_5898 n} (h : A ≤ B) : aux_sym_4713 A ≤ aux_sym_4713 B :=
  Submodule.span_mono (Set.image_mono h)

theorem aux_eq_lem_5850 (A B : aux_sym_5898 n) : aux_sym_4713 (A ⊔ B) = aux_sym_4713 A ⊔ aux_sym_4713 B := by
  refine le_antisymm ?_ (sup_le (aux_le_lem_5984 le_sup_left) (aux_le_lem_5984 le_sup_right))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [← aux_eq_lem_13428, map_add]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩) (Submodule.subset_span ⟨b, hb, rfl⟩)

theorem aux_eq_lem_5616 (A B : aux_sym_5898 n) : aux_sym_4713 (A ⊓ B) = aux_sym_4713 A ⊓ aux_sym_4713 B := by
  refine Submodule.eq_of_le_of_finrank_eq (le_inf (aux_le_lem_5984 inf_le_left) (aux_le_lem_5984 inf_le_right)) ?_
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (aux_sym_4713 A) (aux_sym_4713 B)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [← aux_eq_lem_5850, finrank_eq_lem_22, finrank_eq_lem_22, finrank_eq_lem_22] at h1
  rw [finrank_eq_lem_22]
  omega

theorem aux_eq_lem_16352 : aux_sym_4713 (⊤ : aux_sym_5898 n) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_eq_lem_22, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun]
end

theorem aux_mem_lem_1684 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) : D.Sub (D.aux_decl_364 y) ∧ y ∈ aux_sym_4713 (D.aux_decl_364 y) := by
  let S : Set (aux_sym_5898 D.n) := {U | D.Sub U ∧ y ∈ aux_sym_4713 U}
  have top : (⊤ : aux_sym_5898 D.n) ∈ S := ⟨fun _ _ _ _ => Submodule.mem_top, by rw [aux_eq_lem_16352]; exact Submodule.mem_top⟩
  obtain ⟨U₀, h0, aux_sym_2099⟩ := (wellFounded_lt (α := aux_sym_5898 D.n)).has_min S ⟨⊤, top⟩
  have key : ∀ U ∈ S, U₀ ≤ U := by
    intro U hU
    have hi : U₀ ⊓ U ∈ S := ⟨fun x hx x' hx' => ⟨h0.1 x hx.1 x' hx'.1, hU.1 x hx.2 x' hx'.2⟩,
      by rw [aux_eq_lem_5616]; exact ⟨h0.2, hU.2⟩⟩
    have : ¬ U₀ ⊓ U < U₀ := aux_sym_2099 _ hi
    have e : U₀ ⊓ U = U₀ := by
      by_contra aux_sym_8036
      exact this (lt_of_le_of_ne inf_le_left aux_sym_8036)
    rw [← e]
    exact inf_le_right
  have hm : D.aux_decl_364 y = U₀ := le_antisymm (sInf_le h0) (le_sInf key)
  rw [hm]
  exact h0

section
variable {n : ℕ} (L : MatrixSumStruct n) (R : Type) [CommRing R]

theorem aux_eq_lem_3232 (x x' : aux_sym_3583 n R) : ad L R x *ᵥ x' = -(ad L R x' *ᵥ x) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, sum_eq_lem_240, Pi.neg_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [L.alt i j k]
  push_cast
  ring
end

theorem complex_eq_lem_121 {n : ℕ} (L : MatrixSumStruct n) (x x' : aux_sym_3583 n ℚ) :
    ad L ℂ (aux_sym_135 (aux_sym_8218 x)) *ᵥ aux_sym_135 (aux_sym_8218 x') = aux_sym_135 (aux_sym_8218 (ad L ℚ x *ᵥ x')) := by
  ext k
  simp only [aux_sym_135, aux_sym_8218, Matrix.mulVec, dotProduct, sum_eq_lem_240]
  push_cast
  rfl

theorem aux_eq_zero_lem_112 {n : ℕ} {x : aux_sym_3583 n ℚ} (h : aux_sym_135 (aux_sym_8218 x) = 0) : x = 0 := by
  ext i
  have := congrFun h i
  simpa [aux_sym_135, aux_sym_8218] using this

theorem aux_iff_lem_621 {D : AuxStruct54} {U : aux_sym_5898 D.n} {z : aux_sym_3583 D.n ℚ} : z ∈ D.aux_sym_5619 U ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ z = 0 := by
  unfold AuxStruct54.aux_sym_5619
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem aux_eq_zero_lem_1884 (D : AuxStruct54) (U : aux_sym_5898 D.n) (e b : aux_sym_3583 D.n ℚ) (he : e ∈ D.aux_sym_5619 U) (hb : b ∈ D.aux_sym_1508 U) :
    e ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ b = 0 := by
  unfold AuxStruct54.aux_sym_1508 at hb
  induction hb using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, x', hx', rfl⟩ := hw
    rw [aux_eq_lem_932, aux_eq_lem_3232, aux_iff_lem_621.mp he x hx, neg_zero]
    simp
  | zero => simp
  | add u v _ _ hu aux_sym_6589 => rw [aux_eq_lem_986, hu, aux_sym_6589, add_zero]
  | smul a u _ hu => rw [Matrix.mulVec_smul, dotProduct_smul, hu, smul_zero]

theorem aux_eq_lem_9377 (D : AuxStruct54) (U : aux_sym_5898 D.n) (hU : AuxNs2617 D.L (aux_sym_13 U)) : U ⊓ D.aux_sym_5619 U = ⊥ := by
  have hz : ∀ a ∈ aux_sym_13 U, ∀ b ∈ aux_sym_13 (U ⊓ D.aux_sym_5619 U), aux_sym_1028 D.L ℂ a b = 0 := by
    intro a ha b hb
    unfold aux_sym_13 at hb
    induction hb using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨w, hw, rfl⟩ := hw
      unfold aux_sym_13 at ha
      induction ha using Submodule.span_induction with
      | mem v aux_sym_6589 =>
        obtain ⟨v, aux_sym_6589, rfl⟩ := aux_sym_6589
        show ad D.L ℂ _ *ᵥ _ = 0
        rw [complex_eq_lem_121, aux_iff_lem_621.mp hw.2 v aux_sym_6589]
        ext i
        simp [aux_sym_135, aux_sym_8218]
      | zero => show ad D.L ℂ 0 *ᵥ _ = 0; simp [ad]
      | add u v _ _ hu aux_sym_6589 =>
        show ad D.L ℂ (u + v) *ᵥ _ = 0
        rw [aux_eq_lem_13817, Matrix.add_mulVec]
        exact (congrArg₂ (· + ·) hu aux_sym_6589).trans (add_zero 0)
      | smul a u _ hu =>
        show ad D.L ℂ (a • u) *ᵥ _ = 0
        rw [aux_eq_lem_326, Matrix.smul_mulVec]
        exact (congrArg _ hu).trans (smul_zero a)
    | zero => show ad D.L ℂ a *ᵥ 0 = 0; simp
    | add u v _ _ hu aux_sym_6589 =>
      show ad D.L ℂ a *ᵥ (u + v) = 0
      rw [Matrix.mulVec_add]
      exact (congrArg₂ (· + ·) hu aux_sym_6589).trans (add_zero 0)
    | smul c u _ hu =>
      show ad D.L ℂ a *ᵥ (c • u) = 0
      rw [Matrix.mulVec_smul]
      exact (congrArg _ hu).trans (smul_zero c)
  have hle : aux_sym_13 (U ⊓ D.aux_sym_5619 U) ≤ aux_sym_13 U := Submodule.span_mono (Set.image_mono inf_le_left)
  have hI := hU.2 (aux_sym_13 (U ⊓ D.aux_sym_5619 U)) hle (fun a ha b hb => by rw [hz a ha b hb]; exact Submodule.zero_mem _)
    (fun a ha b hb => hz a (hle ha) b hb)
  rw [eq_bot_iff]
  intro w hw
  have : aux_sym_135 (aux_sym_8218 w) ∈ aux_sym_13 (U ⊓ D.aux_sym_5619 U) := Submodule.subset_span ⟨w, hw, rfl⟩
  rw [hI] at this
  exact (Submodule.mem_bot ℚ).mpr (aux_eq_zero_lem_112 ((Submodule.mem_bot ℂ).mp this))

theorem aux_le_lem_6488 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) (𝔢 U : aux_sym_5898 D.n) (hm' : D.aux_decl_364 y = aux_sym_5578 y ⊔ (𝔢 ⊔ U)) (h_step_44431 : D.Sub 𝔢)
    (hc : ∀ a ∈ 𝔢, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0) : D.aux_sym_1508 (D.aux_decl_364 y) ≤ 𝔢 ⊔ D.aux_sym_1508 U := by
  have hW : 𝔢 ⊔ U ≤ D.aux_decl_364 y := by rw [hm']; exact le_sup_right
  have aux_sym_1439 : ∀ z ∈ aux_sym_5578 y, ∀ w ∈ D.aux_decl_364 y, ad D.L ℚ w *ᵥ z = 0 := fun z hz w hw =>
    aux_iff_lem_621.mp (Submodule.mem_inf.mp (show z ∈ D.aux_decl_364 y ⊓ D.aux_sym_5619 (D.aux_decl_364 y) from hz)).2 w hw
  have hB : ∀ w ∈ 𝔢 ⊔ U, ∀ w' ∈ 𝔢 ⊔ U, ad D.L ℚ w *ᵥ w' ∈ 𝔢 ⊔ D.aux_sym_1508 U := by
    intro w hw w' hw'
    obtain ⟨e, he, u, hu, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨e', aux_sym_7719, u', hu', rfl⟩ := Submodule.mem_sup.mp hw'
    have h1 : ad D.L ℚ e *ᵥ u' = 0 := (hc e he u' hu').1
    have h2 : ad D.L ℚ u *ᵥ e' = 0 := (hc e' aux_sym_7719 u hu).2
    rw [aux_eq_lem_13817, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, h1, h2, add_zero, zero_add]
    exact Submodule.add_mem_sup (h_step_44431 e he e' aux_sym_7719) (by unfold AuxStruct54.aux_sym_1508; exact Submodule.subset_span ⟨u, hu, u', hu', rfl⟩)
  refine (Submodule.span_le.mpr ?_ : D.aux_sym_1508 (D.aux_decl_364 y) ≤ _)
  rintro _ ⟨x, hx, x', hx', rfl⟩
  rw [hm'] at hx hx'
  obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨z', hz', w', hw', rfl⟩ := Submodule.mem_sup.mp hx'
  have a1 : ad D.L ℚ z *ᵥ (z' + w') = 0 := by
    rw [aux_eq_lem_3232, aux_sym_1439 z hz _ (by rw [hm']; exact Submodule.add_mem_sup hz' hw'), neg_zero]
  have a2 : ad D.L ℚ w *ᵥ z' = 0 := aux_sym_1439 z' hz' w (hW hw)
  rw [aux_eq_lem_13817, Matrix.add_mulVec, a1, zero_add, Matrix.mulVec_add, a2, zero_add]
  exact hB w hw w' hw'

theorem aux_lem_7707 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) (hy : y ∈ D.X) (hr : D.aux_decl_364 y = aux_sym_5578 y ⊔ D.aux_sym_1508 (D.aux_decl_364 y)) (𝔢 U : aux_sym_5898 D.n)
    (hd : AuxNs998 y U 𝔢) (hU : AuxNs2617 D.L (aux_sym_13 U)) (N N' N'' : ℕ) (h1 : D.AuxNs313 (aux_sym_5578 y) N) (h2 : D.AuxNs313 𝔢 N')
    (h3 : D.AuxNs313 U N'') : D.AuxStruct232 y (N * N' * N'') := by
  obtain ⟨hsub, hrs⟩ := aux_mem_lem_1684 D y
  obtain ⟨hex, htU, hsum, aux_sym_4296, -⟩ := hd
  obtain ⟨⟨⟨-, h_step_44431, -⟩, -⟩, -⟩ := hex
  obtain ⟨⟨-, h_step_11231, -⟩, -⟩ := htU
  have hm' : D.aux_decl_364 y = aux_sym_5578 y ⊔ (𝔢 ⊔ U) := by rw [hsum]; exact hr
  have aux_sym_1439 : ∀ z ∈ aux_sym_5578 y, z ∈ D.aux_sym_5619 (D.aux_decl_364 y) := fun z hz =>
    (Submodule.mem_inf.mp (show z ∈ D.aux_decl_364 y ⊓ D.aux_sym_5619 (D.aux_decl_364 y) from hz)).2
  have he : 𝔢 ≤ D.aux_sym_1508 (D.aux_decl_364 y) := by rw [← hsum]; exact le_sup_left
  have hu : U ≤ D.aux_sym_1508 (D.aux_decl_364 y) := by rw [← hsum]; exact le_sup_right
  have aux_sym_9003 : ∀ a ∈ aux_sym_5578 y, ∀ b ∈ 𝔢, a ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ b = 0 := fun a ha b hb =>
    aux_eq_zero_lem_1884 D (D.aux_decl_364 y) a b (aux_sym_1439 a ha) (he hb)
  have aux_sym_6212 : ∀ a ∈ aux_sym_5578 y, ∀ b ∈ U, a ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ b = 0 := fun a ha b hb =>
    aux_eq_zero_lem_1884 D (D.aux_decl_364 y) a b (aux_sym_1439 a ha) (hu hb)
  have hbot := aux_eq_lem_9377 D U hU
  have hdU : D.aux_sym_1508 U ≤ U := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact h_step_11231 x hx x' hx')
  have aux_sym_2337 : ∀ a ∈ 𝔢, ∀ b ∈ U, a ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ b = 0 := by
    intro a ha b hb
    have hc : ∀ a ∈ 𝔢, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0 := fun a ha b hb =>
      ⟨by rw [aux_eq_lem_3232, aux_iff_lem_621.mp (aux_sym_4296 ha) b hb, neg_zero], aux_iff_lem_621.mp (aux_sym_4296 ha) b hb⟩
    have hb1 : b ∈ 𝔢 ⊔ D.aux_sym_1508 U := aux_le_lem_6488 D y 𝔢 U hm' h_step_44431 hc (hu hb)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hb1
    have hpU : p ∈ U := by
      have := Submodule.sub_mem U hb (hdU hq)
      simpa using this
    have hp0 : p = 0 := by
      have : p ∈ U ⊓ D.aux_sym_5619 U := Submodule.mem_inf.mpr ⟨hpU, aux_sym_4296 hp⟩
      rw [hbot] at this
      exact (Submodule.mem_bot ℚ).mp this
    rw [hp0, zero_add]
    exact aux_eq_zero_lem_1884 D U a q (aux_sym_4296 ha) hq
  refine ⟨D.aux_decl_364 y, ⟨hy, hsub, hrs⟩, fun x hx x' hx' => hsub x hx x' hx', ?_⟩
  rw [show D.aux_decl_364 y = aux_sym_5578 y ⊔ 𝔢 ⊔ U by rw [sup_assoc]; exact hm']
  exact aux_lem_23209 D _ _ _ N N' N'' aux_sym_9003 aux_sym_6212 aux_sym_2337 h1 h2 h3

def auxDef_8387 : Prop := ∀ D : AuxStruct54, ∀ y ∈ D.X, D.aux_decl_364 y = aux_sym_5578 y ⊔ D.aux_sym_1508 (D.aux_decl_364 y)
def submoduleComplexDef_13 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ y ∈ D.X,
  aux_sym_13 (aux_sym_5578 y) ≤ Submodule.span ℂ {z ∈ aux_sym_13 (aux_sym_5578 y) | aux_sym_9732 c (ad D.L ℂ z)}
def auxDef_7719 : Prop := ∀ D : AuxStruct54, ∀ y ∈ D.X, ∃ 𝔢 U, AuxNs998 (D := D) y U 𝔢
def auxDef_13962 : Prop := ∀ D : AuxStruct54, ∀ y ∈ D.X, ∀ 𝔢 U, AuxNs998 (D := D) y U 𝔢 → AuxNs2617 D.L (aux_sym_13 𝔢) ∧ AuxNs2617 D.L (aux_sym_13 U)

theorem aux_lem_32697 : auxDef_8387 → submoduleComplexDef_13 → auxDef_7719 → auxDef_13962 → complexDef_162 := by
  intro hr hz he hk D
  obtain ⟨c, hc⟩ := hz D
  exact ⟨c, fun y hy => ⟨he D y hy, hr D y hy, hc y hy, fun 𝔢 U hd => ⟨(hk D y hy 𝔢 U hd).1,
    (hk D y hy 𝔢 U hd).2, fun N N' N'' h1 h2 h3 =>
      aux_lem_7707 D y hy (hr D y hy) 𝔢 U hd (hk D y hy 𝔢 U hd).2 N N' N'' h1 h2 h3⟩⟩⟩

section
variable {n : ℕ} (L : MatrixSumStruct n)

theorem aux_eq_lem_7720 (u v : aux_sym_3583 n ℚ) : aux_sym_8218 u ⬝ᵥ aux_sym_9261 L ℝ *ᵥ aux_sym_8218 v = ((u ⬝ᵥ aux_sym_9261 L ℚ *ᵥ v : ℚ) : ℝ) := by
  simp only [aux_sym_8218, aux_sym_9261, dotProduct, Matrix.mulVec, Matrix.of_apply]
  push_cast
  rfl

theorem aux_eq_lem_3402 (x x' : aux_sym_3583 n ℚ) : ad L ℝ (aux_sym_8218 x) *ᵥ aux_sym_8218 x' = aux_sym_8218 (ad L ℚ x *ᵥ x') := by
  ext k
  simp only [aux_sym_8218, Matrix.mulVec, dotProduct, sum_eq_lem_240]
  push_cast
  rfl

theorem mem_of_submodule_lem_19 (V W : aux_sym_5898 n) (T : Submodule ℝ (aux_sym_3583 n ℝ)) (h : ∀ x ∈ V, ∀ x' ∈ W, aux_sym_8218 (ad L ℚ x *ᵥ x') ∈ T) :
    ∀ a ∈ aux_sym_4713 V, ∀ b ∈ aux_sym_4713 W, ad L ℝ a *ᵥ b ∈ T := by
  intro a ha b hb
  unfold aux_sym_4713 at hb
  induction hb using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨w, hw, rfl⟩ := hw
    unfold aux_sym_4713 at ha
    induction ha using Submodule.span_induction with
    | mem v aux_sym_6589 =>
      obtain ⟨v, aux_sym_6589, rfl⟩ := aux_sym_6589
      rw [aux_eq_lem_3402]
      exact h v aux_sym_6589 w hw
    | zero => rw [show ad L ℝ 0 = 0 by simp [ad], Matrix.zero_mulVec]; exact T.zero_mem
    | add u v _ _ hu aux_sym_6589 => rw [aux_eq_lem_13817, Matrix.add_mulVec]; exact T.add_mem hu aux_sym_6589
    | smul c u _ hu => rw [aux_eq_lem_326, Matrix.smul_mulVec]; exact T.smul_mem c hu
  | zero => rw [Matrix.mulVec_zero]; exact T.zero_mem
  | add u v _ _ hu aux_sym_6589 => rw [Matrix.mulVec_add]; exact T.add_mem hu aux_sym_6589
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact T.smul_mem c hu

theorem aux_lem_20268 (y a b : aux_sym_3583 n ℝ) : ad L ℝ y *ᵥ (ad L ℝ a *ᵥ b) =
    ad L ℝ a *ᵥ (ad L ℝ y *ᵥ b) + ad L ℝ (ad L ℝ y *ᵥ a) *ᵥ b := by
  rw [aux_eq_lem_7636, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel
end

theorem aux_eq_zero_lem_1294 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) (hy : y ∈ D.X) (V : aux_sym_5898 D.n)
    (hV : ∀ x ∈ aux_sym_4713 V, ad D.L ℝ y *ᵥ x ∈ aux_sym_4713 V) (u : aux_sym_3583 D.n ℚ) (hu : u ∈ V)
    (h0 : ∀ v ∈ V, u ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ v = 0) : u = 0 := by
  have hP : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ hy
  obtain ⟨-, hpd⟩ := hP
  have aux_sym_8385 : ∀ w ∈ aux_sym_4713 V, aux_sym_8218 u ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ w = 0 := by
    intro w hw
    unfold aux_sym_4713 at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, aux_sym_6589, rfl⟩ := hw
      rw [aux_eq_lem_7720, h0 v aux_sym_6589, Rat.cast_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [Matrix.mulVec_add, dotProduct_add, ha, hb, add_zero]
    | smul c a _ ha => rw [Matrix.mulVec_smul, dotProduct_smul, ha, smul_zero]
  have hcu : aux_sym_8218 u ∈ aux_sym_4713 V := Submodule.subset_span ⟨u, hu, rfl⟩
  have hw : (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ aux_sym_8218 u ∈ aux_sym_4713 V := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]
    exact (aux_sym_4713 V).add_mem hcu ((aux_sym_4713 V).smul_mem _ (hV _ (hV _ hcu)))
  by_contra aux_sym_8036
  have hx : aux_sym_8218 u ≠ 0 := by
    intro h
    apply aux_sym_8036
    ext i
    have := congrFun h i
    simpa [aux_sym_8218] using this
  have hpos := hpd.dotProduct_mulVec_pos hx
  rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, dotProduct_neg, star_trivial, aux_sym_8385 _ hw, neg_zero] at hpos
  exact lt_irrefl _ hpos

theorem aux_mem_lem_1373 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) : ∀ x ∈ aux_sym_4713 (D.aux_decl_364 y), ad D.L ℝ y *ᵥ x ∈ aux_sym_4713 (D.aux_decl_364 y) := by
  obtain ⟨hsub, hrs⟩ := aux_mem_lem_1684 D y
  have h_step_56129 : ∀ x ∈ D.aux_decl_364 y, ∀ x' ∈ D.aux_decl_364 y, aux_sym_8218 (ad D.L ℚ x *ᵥ x') ∈ aux_sym_4713 (D.aux_decl_364 y) := fun x hx x' hx' =>
    Submodule.subset_span ⟨_, hsub x hx x' hx', rfl⟩
  exact fun x hx => mem_of_submodule_lem_19 D.L _ _ (aux_sym_4713 (D.aux_decl_364 y)) h_step_56129 y hrs x hx

theorem aux_mem_lem_806 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) : ∀ x ∈ aux_sym_4713 (D.aux_sym_1508 (D.aux_decl_364 y)), ad D.L ℝ y *ᵥ x ∈ aux_sym_4713 (D.aux_sym_1508 (D.aux_decl_364 y)) := by
  set M := D.aux_decl_364 y with h_step_20107
  have h_step_48531 := aux_mem_lem_1373 D y
  have h_step_37214 : D.aux_sym_1508 M = Submodule.span ℚ {z | ∃ x ∈ M, ∃ x' ∈ M, z = ad D.L ℚ x *ᵥ x'} := rfl
  have hgd : ∀ x ∈ M, ∀ x' ∈ M, aux_sym_8218 (ad D.L ℚ x *ᵥ x') ∈ aux_sym_4713 (D.aux_sym_1508 M) := fun x hx x' hx' =>
    Submodule.subset_span ⟨_, (by rw [h_step_37214]; exact Submodule.subset_span ⟨x, hx, x', hx', rfl⟩), rfl⟩
  intro x hx
  rw [h_step_37214, submodule_eq_lem_44] at hx
  rw [h_step_37214, submodule_eq_lem_44]
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩ := hw
    rw [← aux_eq_lem_3402, aux_lem_20268]
    have hca : aux_sym_8218 a ∈ aux_sym_4713 M := Submodule.subset_span ⟨a, ha, rfl⟩
    have hcb : aux_sym_8218 b ∈ aux_sym_4713 M := Submodule.subset_span ⟨b, hb, rfl⟩
    have e := submodule_eq_lem_44 (n := D.n) {z | ∃ x ∈ M, ∃ x' ∈ M, z = ad D.L ℚ x *ᵥ x'}
    rw [← h_step_37214] at e
    rw [← e]
    exact (aux_sym_4713 (D.aux_sym_1508 M)).add_mem (mem_of_submodule_lem_19 D.L M M _ hgd _ hca _ (h_step_48531 _ hcb))
      (mem_of_submodule_lem_19 D.L M M _ hgd _ (h_step_48531 _ hca) _ hcb)
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu aux_sym_6589 => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu aux_sym_6589
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hu

theorem aux_mem_lem_2195 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) : ∀ z ∈ aux_sym_5578 y, z ∈ D.aux_sym_5619 (D.aux_decl_364 y) := fun z hz =>
  (Submodule.mem_inf.mp (show z ∈ D.aux_decl_364 y ⊓ D.aux_sym_5619 (D.aux_decl_364 y) from hz)).2

theorem aux_eq_lem_14064 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) (hy : y ∈ D.X) : aux_sym_5578 y ⊓ D.aux_sym_1508 (D.aux_decl_364 y) = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  obtain ⟨hu1, hu2⟩ := Submodule.mem_inf.mp hu
  exact (Submodule.mem_bot ℚ).mpr (aux_eq_zero_lem_1294 D y hy _ (aux_mem_lem_806 D y) u hu2
    fun v aux_sym_6589 => aux_eq_zero_lem_1884 D (D.aux_decl_364 y) u v (aux_mem_lem_2195 D y u hu1) aux_sym_6589)

theorem aux_lem_7799 : auxDef_8387 := by
  intro D y hy
  obtain ⟨hsub, hrs⟩ := aux_mem_lem_1684 D y
  have h_step_48531 := aux_mem_lem_1373 D y
  have h_step_43703 := aux_eq_lem_14064 D y hy
  set M := D.aux_decl_364 y with h_step_20107
  have h_step_37214 : D.aux_sym_1508 M = Submodule.span ℚ {z | ∃ x ∈ M, ∃ x' ∈ M, z = ad D.L ℚ x *ᵥ x'} := rfl
  have h_step_53173 : D.aux_sym_1508 M ≤ M := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact hsub x hx x' hx')
  have h_step_52167 : aux_sym_5578 y ≤ M := fun z hz => (Submodule.mem_inf.mp (show z ∈ D.aux_decl_364 y ⊓ D.aux_sym_5619 (D.aux_decl_364 y) from hz)).1
  let B := Matrix.toBilin' (aux_sym_9261 D.L ℚ)
  have hK : M ⊓ B.orthogonal (D.aux_sym_1508 M) ≤ aux_sym_5578 y := by
    intro u hu
    obtain ⟨h_step_25400, huo⟩ := Submodule.mem_inf.mp hu
    have ho : ∀ v ∈ D.aux_sym_1508 M, u ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ v = 0 := by
      intro v aux_sym_6589
      have : Matrix.toBilin' (aux_sym_9261 D.L ℚ) v u = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp huo) v aux_sym_6589
      rw [Matrix.toBilin'_apply'] at this
      rw [aux_eq_lem_9209]
      exact this
    refine Submodule.mem_inf.mpr ⟨h_step_25400, aux_iff_lem_621.mpr fun a ha => ?_⟩
    refine aux_eq_zero_lem_1294 D y hy M h_step_48531 _ (hsub a ha u h_step_25400) fun b hb => ?_
    rw [aux_eq_lem_3232, neg_dotProduct, ← aux_eq_lem_932, ho _ (by rw [h_step_37214]; exact Submodule.subset_span ⟨a, ha, b, hb, rfl⟩), neg_zero]
  obtain ⟨O, hO⟩ : ∃ O, O = B.orthogonal (D.aux_sym_1508 M) := ⟨_, rfl⟩
  have hK' : M ⊓ O ≤ aux_sym_5578 y := by rw [hO]; exact hK
  have f1 := Submodule.finrank_sup_add_finrank_inf_eq (aux_sym_5578 y) (D.aux_sym_1508 M)
  rw [h_step_43703, finrank_bot] at f1
  have f2 : Module.finrank ℚ ↥(M ⊔ O) + Module.finrank ℚ ↥(M ⊓ O) = Module.finrank ℚ ↥M + Module.finrank ℚ ↥O :=
    Submodule.finrank_sup_add_finrank_inf_eq M O
  have aux_sym_2616 : D.n ≤ Module.finrank ℚ (D.aux_sym_1508 M) + Module.finrank ℚ O := by
    rw [hO]
    have f := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) (D.aux_sym_1508 M)
    rw [Module.finrank_fin_fun] at f
    exact le_of_le_of_eq (Nat.le_add_right _ _) f.symm
  have aux_sym_9157 : Module.finrank ℚ ↥(M ⊔ O) ≤ D.n := le_of_le_of_eq (Submodule.finrank_le (M ⊔ O)) (Module.finrank_fin_fun ℚ)
  have aux_sym_3991 : Module.finrank ℚ ↥(M ⊓ O) ≤ Module.finrank ℚ ↥(aux_sym_5578 y) := Submodule.finrank_mono hK'
  have hle : aux_sym_5578 y ⊔ D.aux_sym_1508 M ≤ M := sup_le h_step_52167 h_step_53173
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

theorem complex_mem_of_submodule_lem_2 {n : ℕ} (L : MatrixSumStruct n) (V W : aux_sym_5898 n) (T : Submodule ℂ (aux_sym_3583 n ℂ))
    (h : ∀ x ∈ V, ∀ x' ∈ W, aux_sym_135 (aux_sym_8218 (ad L ℚ x *ᵥ x')) ∈ T) : ∀ a ∈ aux_sym_13 V, ∀ b ∈ aux_sym_13 W, ad L ℂ a *ᵥ b ∈ T := by
  intro a ha b hb
  unfold aux_sym_13 at hb
  induction hb using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨w, hw, rfl⟩ := hw
    unfold aux_sym_13 at ha
    induction ha using Submodule.span_induction with
    | mem v aux_sym_6589 =>
      obtain ⟨v, aux_sym_6589, rfl⟩ := aux_sym_6589
      rw [complex_eq_lem_121]
      exact h v aux_sym_6589 w hw
    | zero => rw [show ad L ℂ 0 = 0 by simp [ad], Matrix.zero_mulVec]; exact T.zero_mem
    | add u v _ _ hu aux_sym_6589 => rw [aux_eq_lem_13817, Matrix.add_mulVec]; exact T.add_mem hu aux_sym_6589
    | smul c u _ hu => rw [aux_eq_lem_326, Matrix.smul_mulVec]; exact T.smul_mem c hu
  | zero => rw [Matrix.mulVec_zero]; exact T.zero_mem
  | add u v _ _ hu aux_sym_6589 => rw [Matrix.mulVec_add]; exact T.add_mem hu aux_sym_6589
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact T.smul_mem c hu

theorem aux_lem_18385 (D : AuxStruct54) (V : aux_sym_5898 D.n) (hV : D.Sub V) : aux_sym_6671.Lie.Sub D.L (aux_sym_13 V) := fun a ha b hb =>
  complex_mem_of_submodule_lem_2 D.L V V (aux_sym_13 V) (fun x hx x' hx' => Submodule.subset_span ⟨_, hV x hx x' hx', rfl⟩) a ha b hb

def complexDef_619 : Prop := ∀ D : AuxStruct54, ∀ y ∈ D.X, ∀ 𝔢 U, AuxNs998 (D := D) y U 𝔢 →
  (∀ I ≤ aux_sym_13 𝔢, (∀ a ∈ aux_sym_13 𝔢, ∀ b ∈ I, aux_sym_1028 D.L ℂ a b ∈ I) → (∀ a ∈ I, AuxNs4985 D.L a I) → I = ⊥) ∧
  (∀ I ≤ aux_sym_13 U, (∀ a ∈ aux_sym_13 U, ∀ b ∈ I, aux_sym_1028 D.L ℂ a b ∈ I) → (∀ a ∈ I, AuxNs4985 D.L a I) → I = ⊥)

theorem aux_lem_11359 (h : complexDef_619) : auxDef_13962 := by
  intro D y hy 𝔢 U hd
  have h2 := h D y hy 𝔢 U hd
  obtain ⟨hex, htU, -, -, -⟩ := hd
  obtain ⟨⟨⟨-, h_step_44431, -⟩, -⟩, -⟩ := hex
  obtain ⟨⟨-, h_step_11231, -⟩, -⟩ := htU
  exact ⟨⟨aux_lem_18385 D 𝔢 h_step_44431, h2.1⟩, ⟨aux_lem_18385 D U h_step_11231, h2.2⟩⟩

theorem aux_lem_27373 (hz : submoduleComplexDef_13) (he : auxDef_7719) (hk : complexDef_619) : complexDef_162 :=
  aux_lem_32697 aux_lem_7799 hz he (aux_lem_11359 hk)

theorem aux_mem_lem_1770 (D : AuxStruct54) (V : aux_sym_5898 D.n) (y : aux_sym_3583 D.n ℝ) (h : D.aux_sym_5787 V y) : ∀ x ∈ aux_sym_4713 V, ad D.L ℝ y *ᵥ x ∈ aux_sym_4713 V := by
  intro x hx
  unfold aux_sym_4713 at hx
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, aux_sym_6589, rfl⟩ := hw
    exact h.2.2 v aux_sym_6589
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu aux_sym_6589 => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu aux_sym_6589
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hu

theorem aux_le_lem_1583 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) (hy : y ∈ D.X) (𝔢 U : aux_sym_5898 D.n) (hd : AuxNs998 y U 𝔢) :
    U ⊓ D.aux_sym_5619 U = ⊥ ∧ 𝔢 ⊓ D.aux_sym_5619 𝔢 = ⊥ ∧ U ≤ D.aux_sym_1508 U ∧ 𝔢 ≤ D.aux_sym_1508 𝔢 := by
  have hr := aux_lem_7799 D y hy
  have h_step_43703 := aux_eq_lem_14064 D y hy
  obtain ⟨hsub, -⟩ := aux_mem_lem_1684 D y
  obtain ⟨hex, htU, hsum, aux_sym_4296, -⟩ := hd
  obtain ⟨⟨⟨-, h_step_44431, -⟩, -⟩, -⟩ := hex
  obtain ⟨⟨-, h_step_11231, -⟩, -⟩ := htU
  have hm' : D.aux_decl_364 y = aux_sym_5578 y ⊔ (𝔢 ⊔ U) := by rw [hsum]; exact hr
  have h_step_53173 : D.aux_sym_1508 (D.aux_decl_364 y) ≤ D.aux_decl_364 y :=
    Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact hsub x hx x' hx')
  have he : 𝔢 ≤ D.aux_sym_1508 (D.aux_decl_364 y) := by rw [← hsum]; exact le_sup_left
  have hu : U ≤ D.aux_sym_1508 (D.aux_decl_364 y) := by rw [← hsum]; exact le_sup_right
  have hc : ∀ a ∈ 𝔢, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0 := fun a ha b hb =>
    ⟨by rw [aux_eq_lem_3232, aux_iff_lem_621.mp (aux_sym_4296 ha) b hb, neg_zero], aux_iff_lem_621.mp (aux_sym_4296 ha) b hb⟩
  have key : ∀ c ∈ D.aux_sym_1508 (D.aux_decl_364 y), (∀ a ∈ 𝔢, ad D.L ℚ a *ᵥ c = 0) → (∀ b ∈ U, ad D.L ℚ b *ᵥ c = 0) → c = 0 := by
    intro c hcd h1 h2
    have hcz : c ∈ aux_sym_5578 y := by
      refine Submodule.mem_inf.mpr ⟨h_step_53173 hcd, aux_iff_lem_621.mpr fun x hx => ?_⟩
      rw [hm'] at hx
      obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨e, aux_sym_7719, u, hu', rfl⟩ := Submodule.mem_sup.mp hw
      have a0 : ad D.L ℚ z *ᵥ c = 0 := by
        rw [aux_eq_lem_3232, aux_iff_lem_621.mp (aux_mem_lem_2195 D y z hz) c (h_step_53173 hcd), neg_zero]
      rw [aux_eq_lem_13817, aux_eq_lem_13817, Matrix.add_mulVec, Matrix.add_mulVec, a0, h1 e aux_sym_7719, h2 u hu', add_zero, add_zero]
    have : c ∈ aux_sym_5578 y ⊓ D.aux_sym_1508 (D.aux_decl_364 y) := Submodule.mem_inf.mpr ⟨hcz, hcd⟩
    rw [h_step_43703] at this
    exact (Submodule.mem_bot ℚ).mp this
  have h_step_24890 : U ⊓ D.aux_sym_5619 U = ⊥ := by
    rw [eq_bot_iff]
    intro c hc'
    obtain ⟨hc1, aux_sym_514⟩ := Submodule.mem_inf.mp hc'
    exact (Submodule.mem_bot ℚ).mpr (key c (hu hc1) (fun a ha => (hc a ha c hc1).1) (fun b hb => aux_iff_lem_621.mp aux_sym_514 b hb))
  have aux_sym_9789 : 𝔢 ⊓ D.aux_sym_5619 𝔢 = ⊥ := by
    rw [eq_bot_iff]
    intro c hc'
    obtain ⟨hc1, aux_sym_514⟩ := Submodule.mem_inf.mp hc'
    exact (Submodule.mem_bot ℚ).mpr (key c (he hc1) (fun a ha => aux_iff_lem_621.mp aux_sym_514 a ha) (fun b hb => (hc c hc1 b hb).2))
  have hdU : D.aux_sym_1508 U ≤ U := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact h_step_11231 x hx x' hx')
  have h_step_9963 : D.aux_sym_1508 𝔢 ≤ 𝔢 := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact h_step_44431 x hx x' hx')
  refine ⟨h_step_24890, aux_sym_9789, fun b hb => ?_, fun b hb => ?_⟩
  · have hb1 : b ∈ 𝔢 ⊔ D.aux_sym_1508 U := aux_le_lem_6488 D y 𝔢 U hm' h_step_44431 hc (hu hb)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hb1
    have hpU : p ∈ U := by simpa using Submodule.sub_mem U hb (hdU hq)
    have : p ∈ U ⊓ D.aux_sym_5619 U := Submodule.mem_inf.mpr ⟨hpU, aux_sym_4296 hp⟩
    rw [h_step_24890] at this
    rw [(Submodule.mem_bot ℚ).mp this, zero_add]
    exact hq
  · have aux_sym_3668 : D.aux_decl_364 y = aux_sym_5578 y ⊔ (U ⊔ 𝔢) := by rw [sup_comm U 𝔢]; exact hm'
    have aux_sym_514 : ∀ a ∈ U, ∀ b ∈ 𝔢, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0 := fun a ha b hb =>
      ⟨(hc b hb a ha).2, (hc b hb a ha).1⟩
    have hb1 : b ∈ U ⊔ D.aux_sym_1508 𝔢 := aux_le_lem_6488 D y U 𝔢 aux_sym_3668 h_step_11231 aux_sym_514 (he hb)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hb1
    have h_step_43532 : p ∈ 𝔢 := by simpa using Submodule.sub_mem 𝔢 hb (h_step_9963 hq)
    have : p ∈ 𝔢 ⊓ D.aux_sym_5619 𝔢 := Submodule.mem_inf.mpr ⟨h_step_43532, aux_iff_lem_621.mpr fun a ha => (hc a ha p hp).1⟩
    rw [aux_sym_9789] at this
    rw [(Submodule.mem_bot ℚ).mp this, zero_add]
    exact hq

def complexDef_464 : Prop := ∀ D : AuxStruct54, ∀ y ∈ D.X, ∀ V : aux_sym_5898 D.n, D.Sub V → (∀ x ∈ aux_sym_4713 V, ad D.L ℝ y *ᵥ x ∈ aux_sym_4713 V) →
  V ≤ D.aux_sym_1508 V → V ⊓ D.aux_sym_5619 V = ⊥ → ∀ I ≤ aux_sym_13 V, (∀ a ∈ aux_sym_13 V, ∀ b ∈ I, aux_sym_1028 D.L ℂ a b ∈ I) → (∀ a ∈ I, AuxNs4985 D.L a I) → I = ⊥

theorem aux_lem_10927 (h : complexDef_464) : complexDef_619 := by
  intro D y hy 𝔢 U hd
  obtain ⟨h_step_24890, aux_sym_9789, aux_sym_9199, pE⟩ := aux_le_lem_1583 D y hy 𝔢 U hd
  obtain ⟨hex, htU, -, -, -⟩ := hd
  obtain ⟨⟨h_step_23960, -⟩, -⟩ := hex
  obtain ⟨h_step_25206, -⟩ := htU
  exact ⟨h D y hy 𝔢 h_step_23960.2.1 (aux_mem_lem_1770 D 𝔢 y h_step_23960) pE aux_sym_9789, h D y hy U h_step_25206.2.1 (aux_mem_lem_1770 D U y h_step_25206) aux_sym_9199 h_step_24890⟩

theorem aux_lem_3170 (hz : submoduleComplexDef_13) (he : auxDef_7719) (hs : complexDef_464) : complexDef_162 := aux_lem_27373 hz he (aux_lem_10927 hs)

end aux_sym_6671.aux_sym_3199
