module

public import Proofs.Measure.MeasureZmodPrime103
public import Proofs.Measure.MeasureMvpolyPoly20

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
open aux_sym_10033
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K}
namespace AuxNs5423

section AuxNs5259
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem card_eq_lem_126 : Fintype.card (OnePoint (ZMod p)) = p + 1 := by
  rw [show Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) from rfl,
    Fintype.card_option, ZMod.card]
theorem zmod_sum_eq_lem_13 (t : ℝ) : ∑ _s : OnePoint (ZMod p), t = (p + 1) * t := by
  rw [Finset.sum_const, Finset.card_univ, card_eq_lem_126, nsmul_eq_mul]; push_cast; ring
theorem eq_of_zmod_lem_214 (z : OnePoint (ZMod p) → M.F) (s) : zmodDef_95 p z (aux_sym_138 (K := K) p s) = z s := by
  simp only [zmodDef_95]; rw [Function.leftInverse_invFun (aux_sym_138 (K := K) p).injective s]
theorem sum_eq_lem_750 {A : Type*} [AddCommMonoid A] (F : OnePoint K → A) :
    ∑ v ∈ zmodFinsetDef_31 p K, F v = ∑ s, F (aux_sym_138 p s) :=
  Finset.sum_map _ _ _
theorem aux_mem_lem_1245 {P : OnePoint K → Prop} (h : ∀ s, P (aux_sym_138 p s)) : ∀ v ∈ zmodFinsetDef_31 p K, P v :=
  fun _ aux_sym_6589 => by obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 aux_sym_6589; exact h s
theorem aux_sym_3539 : aux_sym_138 p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : K) : OnePoint K) := by
  change OnePoint.map (algebraMap (ZMod p) K) ((0 : ZMod p) : OnePoint (ZMod p)) = _
  simp
theorem aux_sym_2753 : aux_sym_138 p OnePoint.infty = (OnePoint.infty : OnePoint K) := rfl
theorem aux_lem_31831 [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) (s : OnePoint (ZMod p)) :
    aux_sym_138 (K := K) p (γ • s) = γ.map (algebraMap (ZMod p) K) • aux_sym_138 (K := K) p s :=
  OnePoint.map_smul (algebraMap (ZMod p) K) γ s
private theorem card_eq_lem_133 : (zmodFinsetDef_31 p K).card = p + 1 := by
  simp only [zmodFinsetDef_31, Finset.card_map, Finset.card_univ, card_eq_lem_126]
end AuxNs5259

variable (z z' : OnePoint (ZMod p) → M.F)
theorem aux_eq_lem_15136 : zmodFinsetDef_13 z = aux_sym_48 p (zmodFinsetDef_31 p K) (zmodDef_95 p z) := rfl
theorem aux_eq_lem_12858 (t : OnePoint K) : (zmodFinsetDef_13 z).aux_sym_347 t = aux_sym_6767 z t := aux_eq_lem_14502 p _ _ t
theorem aux_lem_1408 : AuxNs4528.AuxNs3240 (zmodFinsetDef_31 p K) (zmodDef_95 p z) (zmodFinsetDef_13 z) := aux_lem_17755 p _ _
theorem aux_eq_lem_1857 : aux_sym_2804 (zmodFinsetDef_13 z) = aux_sym_10836 z := aux_eq_lem_12179 p _ _ OnePoint.infty
theorem sum_eq_lem_839 (ξ : aux_sym_3096 p M) :
    AuxNs4528.AuxNs6552 (zmodFinsetDef_31 p K) (zmodDef_95 p z) ξ = ∑ s, AuxNs4528.aux_sym_281 (aux_sym_138 p s) (z s) ξ - ξ.aux_sym_92 := by
  unfold AuxNs4528.AuxNs6552; rw [sum_eq_lem_750]; simp only [eq_of_zmod_lem_214]
theorem dist_sum_le_lem_7 : dist (zmodFinsetDef_13 z) (zmodFinsetDef_13 z') ≤ ∑ s, dist (z s) (z' s) := by
  simpa only [sum_eq_lem_750, eq_of_zmod_lem_214] using (aux_lem_1408 z).aux_le_lem_87 (aux_lem_1408 z')
theorem sum_le_lem_337 : aux_sym_10836 z ≤ ∑ s, aux_sym_2804 (z s) := by
  have h := sum_le_lem_265 p (zmodFinsetDef_31 p K) (zmodDef_95 p z) OnePoint.infty
  simp only [sum_eq_lem_750, eq_of_zmod_lem_214] at h; exact h
theorem dist_sum_le_lem_17 : aux_sym_10836 z ≤ aux_sym_10836 z' + ∑ s, dist (z s) (z' s) := by
  rw [← aux_eq_lem_1857 z, ← aux_eq_lem_1857 z']; unfold aux_sym_2804
  linarith [dist_triangle (zmodFinsetDef_13 z) (zmodFinsetDef_13 z') 0, dist_sum_le_lem_7 z z']
theorem sum_eq_lem_892 (t : OnePoint K) : (aux_sym_6767 z t).aux_sym_181 = ∑ s, (z s).aux_sym_181 := by
  have h := sum_eq_lem_879 p (zmodFinsetDef_31 p K) (zmodDef_95 p z) t
  simp only [sum_eq_lem_750, eq_of_zmod_lem_214] at h; exact h
theorem sum_le_lem_5 (y : M.F) : ∑ s, aux_sym_6129 (z s) y ≤ aux_sym_6129 (zmodFinsetDef_13 z) (AuxNs4528.aux_sym_2745 _ y) := by
  have h := (aux_lem_1408 z).le (AuxNs4528.aux_sym_2745 _ y) (by simp [AuxNs4528.AuxNs1207, AuxNs4528.aux_eq_zero_lem_167])
  rw [AuxNs4528.sum_eq_lem_863, sum_eq_lem_750] at h; simp only [eq_of_zmod_lem_214] at h
  exact h.trans_eq (aux_sym_876 _ _)
theorem aux_eq_lem_11995 (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) :
    zmodFinsetDef_13 (fun s => aux_sym_3844.aux_decl_926 φ hφ (z s)) = (zmodFinsetDef_13 z).hom φ hφ :=
  aux_eq_lem_4104 p _ _ φ hφ
theorem alg_hom_zmod_eq_lem_5 [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) :
    zmodFinsetDef_13 (fun s => z (γ • s)) = (zmodFinsetDef_13 z).aux_sym_1354 (γ.map (algebraMap (ZMod p) K)) := by
  classical
  refine AuxNs4528.aux_eq_lem_763 _ _ fun t => ?_
  rw [AuxNs4528.aux_eq_lem_2935, aux_eq_lem_12858, aux_eq_lem_12858]
  set γ' := γ.map (algebraMap (ZMod p) K)
  have hinv : ∀ u, γ'⁻¹ • aux_sym_138 (K := K) p u = aux_sym_138 p (γ⁻¹ • u) := fun u => by rw [aux_lem_31831, map_inv]
  have h_step_5657 : (zmodFinsetDef_31 p K).image (γ' • ·) = zmodFinsetDef_31 p K := by
    ext v
    simp only [zmodFinsetDef_31, Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨u, hu⟩, aux_sym_6589⟩ => ⟨γ • u, by rw [aux_lem_31831, hu, aux_sym_6589]⟩,
      fun ⟨u, hu⟩ => ⟨aux_sym_138 p (γ⁻¹ • u), ⟨_, rfl⟩, by rw [← aux_lem_31831, smul_inv_smul, hu]⟩⟩
  have h := aux_eq_lem_11481 p (zmodFinsetDef_31 p K) (zmodDef_95 p fun s => z (γ • s)) t γ'
  rw [h_step_5657] at h
  refine h.symm.trans (aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => ?_)
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 aux_sym_6589
  rw [hinv, eq_of_zmod_lem_214, smul_inv_smul]; exact (eq_of_zmod_lem_214 z u).symm
theorem eq_of_nnreal_lem_302 {n n' : M.F} (hn : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ s, aux_sym_6440.AuxNs5301 n n' (z s)) (t : ℝ≥0) :
    zmodFinsetDef_13 (fun s => z s ⊞₂ t • n) = zmodFinsetDef_13 z ⊞₂ AuxNs4528.aux_sym_2745 _ (((p + 1) * t) • n) := by
  have h := sum_eq_of_nnreal_lem_7 p (zmodFinsetDef_31 p K) (zmodDef_95 p z) hn
    (aux_mem_lem_1245 fun s => by rw [eq_of_zmod_lem_214]; exact hk s) (fun _ => t)
  rw [Finset.sum_const, card_eq_lem_133, nsmul_eq_mul] at h; push_cast at h; exact h
theorem eq_of_nnreal_lem_111 {n n' : M.F} (hn : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ s, aux_sym_6440.AuxNs5301 n n' (z s)) (t : ℝ≥0)
    (v : OnePoint K) :
    aux_sym_6767 (fun s => z s ⊞₂ t • n) v = aux_sym_6767 z v ⊞₂ ((p + 1) * t) • n := by
  have h := sum_eq_of_nnreal_lem_13 p (zmodFinsetDef_31 p K) (zmodDef_95 p z) v hn
    (aux_mem_lem_1245 fun s => by rw [eq_of_zmod_lem_214]; exact hk s) (fun _ => t)
  rw [Finset.sum_const, card_eq_lem_133, nsmul_eq_mul] at h; push_cast at h; exact h
theorem of_zmod_lem_168 (γ : GL (Fin 2) (ZMod p)) : aux_sym_10836 (fun s => z (γ • s)) = aux_sym_10836 z :=
  aux_sym_1256.of_zmod_lem_168 γ z
theorem aux_eq_lem_5936 (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) :
    aux_sym_10836 (fun s => aux_sym_3844.aux_decl_926 φ hφ (z s)) = aux_sym_10836 z :=
  eq_of_zmod_lem_2 φ hφ z

omit [Infinite K] in
theorem aux_eq_lem_11636 (c : AuxNs66 M) {y : M.F} (h : aux_sym_6440.AuxNs5301 c.z c.z' y) : c.aux_sym_10573.aux_sym_4638 y = y :=
  aux_sym_6440.aux_eq_lem_550 dense_univ fun a _ => by rw [aux_sym_3844.AuxStruct334.aux_sym_1662]; exact c.aux_eq_lem_15472 (h a)
omit [Infinite K] in
theorem aux_eq_lem_2606 (c : AuxNs66 M) (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) :
    ∃ c' : AuxNs66 N, c'.z = aux_sym_3844.aux_decl_926 φ hφ c.z ∧ c'.z' = aux_sym_3844.aux_decl_926 φ hφ c.z' := by
  obtain ⟨h₁, h₂, h₃⟩ := c.int
  refine ⟨⟨aux_sym_3844.aux_decl_926 φ hφ c.z, aux_sym_3844.aux_decl_926 φ hφ c.z', c.R, aux_sym_3844.aux_lem_8935 φ hφ c.aux_sym_2786,
    ⟨fun a => ?_, ?_, ?_⟩⟩, rfl, rfl⟩ <;> simp only [aux_sym_3844.aux_eq_lem_13902]
  · rw [h₁ a]
  · rw [h₂, AuxStruct26.Hom.aux_eq_lem_15408]
  · rw [h₃, AuxStruct26.Hom.aux_sym_7875]
theorem aux_eq_lem_11834 (c : AuxNs66 M) (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (c' : AuxNs66 N)
    (hz : c'.z = aux_sym_3844.aux_decl_926 φ hφ c.z) (hz' : c'.z' = aux_sym_3844.aux_decl_926 φ hφ c.z') (y : M.F) :
    aux_sym_3844.aux_decl_926 φ hφ (c.aux_sym_10573.aux_sym_4638 y) = c'.aux_sym_10573.aux_sym_4638 (aux_sym_3844.aux_decl_926 φ hφ y) := by
  have e : (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_sym_62 K) y).hom φ hφ = AuxNs4528.aux_sym_2745 _ (aux_sym_3844.aux_decl_926 φ hφ y) :=
    aux_sym_6440.ext (funext fun _ => rfl)
  have h := AuxNs4528.aux_eq_lem_7584 (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_sym_62 K) y) 0 OnePoint.infty c φ hφ c' hz hz'
  rwa [e, AuxNs4528.aux_eq_lem_15809, AuxNs4528.aux_eq_lem_15809, eq_comm] at h

variable (j : ℕ) (s : OnePoint K) (c : AuxNs66 M)
theorem eq_of_zmod_lem_49 (γ : GL (Fin 2) (ZMod p)) (u : OnePoint (ZMod p)) :
    (zmodFinsetDef_13 fun s => z (γ • s)).auxDef_6872 j (aux_sym_138 p u) c = (zmodFinsetDef_13 z).auxDef_6872 j (aux_sym_138 p (γ • u)) c := by
  classical
  rw [alg_hom_zmod_eq_lem_5, AuxNs4528.aux_eq_lem_10616, aux_lem_31831]
theorem aux_lem_27447 (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A)
    (c' : AuxNs66 N) (hz : c'.z = aux_sym_3844.aux_decl_926 φ hφ c.z) (hz' : c'.z' = aux_sym_3844.aux_decl_926 φ hφ c.z') :
    aux_sym_3844.aux_decl_926 φ hφ ((zmodFinsetDef_13 z).auxDef_6872 j s c) =
      (zmodFinsetDef_13 fun s => aux_sym_3844.aux_decl_926 φ hφ (z s)).auxDef_6872 j s c' := by
  rw [aux_eq_lem_11995 z φ hφ, AuxNs4528.aux_eq_lem_7584 _ _ _ _ φ hφ c' hz hz']
theorem aux_eq_lem_1254 : ((zmodFinsetDef_13 z).auxDef_6872 j s c).aux_decl_3 = (aux_sym_6767 z OnePoint.infty).aux_decl_3 := by
  rw [AuxNs4528.aux_eq_lem_6749, ← aux_eq_lem_12858, AuxNs4528.aux_lem_27678]
theorem aux_eq_lem_10187 : aux_sym_2804 ((zmodFinsetDef_13 z).auxDef_6872 j s c) = aux_sym_10836 z := by
  rw [AuxNs4528.aux_eq_lem_10673, aux_eq_lem_1857]
variable {c}
omit [Algebra (ZMod p) K] in
theorem aux_le_lem_2309 (ξ : aux_sym_3096 p M) {y : M.F} (hy : aux_sym_6440.AuxNs5301 c.z c.z' y) :
    aux_sym_6129 ξ (AuxNs4528.aux_sym_2745 _ y) ≤ aux_sym_6129 (ξ.auxDef_6872 j s c) y := by
  simpa only [AuxNs4528.aux_eq_lem_15809, aux_eq_lem_11636 c hy] using AuxNs4528.aux_le_lem_659 ξ (AuxNs4528.aux_sym_2745 _ y) j s c
theorem sum_le_lem_281 {y : M.F} (hy : aux_sym_6440.AuxNs5301 c.z c.z' y) :
    ∑ s, aux_sym_6129 (z s) y ≤ aux_sym_6129 ((zmodFinsetDef_13 z).auxDef_6872 j s c) y :=
  (sum_le_lem_5 z y).trans (aux_le_lem_2309 j s (zmodFinsetDef_13 z) hy)
variable {z} {n n' : M.F}
theorem sum_eq_lem_351 (hn : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ s, aux_sym_6440.AuxNs5301 n n' (z s))
    (h₁ : aux_sym_6440.AuxNs5301 c.z c.z' n) (h₂ : aux_sym_6440.AuxNs5301 c.z c.z' n') :
    aux_sym_6129 ((zmodFinsetDef_13 z).auxDef_6872 j s c) n = ∑ s, aux_sym_6129 (z s) n ∧
      aux_sym_6129 (zmodFinsetDef_13 z) (AuxNs4528.aux_sym_2745 _ n) = ∑ s, aux_sym_6129 (z s) n ∧ aux_sym_5591 n n' ((zmodFinsetDef_13 z).auxDef_6872 j s c) := by
  have : ∑ s, aux_sym_6129 (z s) n + ∑ s, aux_sym_6129 (z s) n' = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun u _ => (hn.aux_sym_6701 (z u)).1 (hk u)
  have := sum_le_lem_281 z j s h₁
  have := sum_le_lem_281 z j s h₂
  have := hn.aux_le_lem_6218 ((zmodFinsetDef_13 z).auxDef_6872 j s c)
  have := aux_le_lem_2309 j s (zmodFinsetDef_13 z) h₁
  have := sum_le_lem_5 z n
  refine ⟨by linarith, by linarith, ?_⟩
  change aux_sym_6129 _ n + aux_sym_6129 _ n' = 0; linarith
theorem of_nnreal_lem_454 (hn : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ s, aux_sym_6440.AuxNs5301 n n' (z s))
    (h₁ : aux_sym_6440.AuxNs5301 c.z c.z' n) (h₂ : aux_sym_6440.AuxNs5301 c.z c.z' n') (t : ℝ≥0) :
    (zmodFinsetDef_13 fun s => z s ⊞₂ t • n).auxDef_6872 j s c ⊞₂ ((p + 1) * t) • n' =
      (zmodFinsetDef_13 z).auxDef_6872 j s c := by
  obtain ⟨e₁, e₂, aux_sym_5649⟩ := sum_eq_lem_351 j s hn hk h₁ h₂
  set m : ℝ≥0 := (p + 1) * t
  have hc : (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 K p) (m • n)).auxDef_6872 j s c = m • n := by
    rw [AuxNs4528.aux_eq_lem_15809, aux_eq_lem_11636 c (c.aux_sym_2786.aux_sym_5039 h₁ m)]
  have hip : aux_sym_6129 ((zmodFinsetDef_13 z).auxDef_6872 j s c) ((AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 K p) (m • n)).auxDef_6872 j s c) =
      aux_sym_6129 (zmodFinsetDef_13 z) (AuxNs4528.aux_sym_2745 _ (m • n)) := by
    rw [hc, AuxNs4528.eq_of_nnreal_lem_331, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, e₁, e₂]
  have h := aux_sym_6440.aux_eq_lem_12610 (aux_sym_8690.aux_decl_811 j s c) (aux_sym_8690.aux_eq_lem_15186 j s c) (aux_sym_8690.aux_eq_lem_4429 j s c) _ _ hip
  change AuxNs4528.auxDef_6872 _ j s c = AuxNs4528.auxDef_6872 _ j s c ⊞₂ AuxNs4528.auxDef_6872 _ j s c at h
  rw [eq_of_nnreal_lem_302 z hn hk t, h, hc]
  exact (hn.smul m).aux_eq_lem_8972 (hn.of_nnreal_lem_149 ((hn.aux_iff_lem_232).2 aux_sym_5649) m)

end AuxNs5423
end aux_sym_4249.aux_sym_1256
