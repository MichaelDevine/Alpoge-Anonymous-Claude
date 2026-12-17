import Proofs.Metric.ZmodPrimeDist9

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

namespace AuxNs4020

theorem zmod_eq_lem_119 {N n : ℕ} [NeZero N] {Δ : Type} {E : aux_sym_1797 → Fin n → ZMod N} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E)
    (hi : Indep E Z) : ∃ E' : aux_sym_1797 → Fin (n + 1) → ZMod N, AuxNs2909 E' ∧ Indep E' Z ∧
      ∀ ω (a : Fin n), E' ω a.castSucc = E ω a := by
  obtain ⟨F, hF, hFi⟩ := aux_lem_9289 (ZMod N) (hE.1.aux_sym_352 hi.2.1)
  have hFE : Indep F E := hFi.mono (aux_sym_1069.aux_lem_22342 F) (aux_sym_1069.aux_sym_10186 E Z)
  have hu : AuxNs2909 (aux_sym_352 E F) := aux_sym_3104.2 ⟨hE, hF, hFE.symm⟩
  have hEF : Indep (aux_sym_352 E F) Z := (hFi.aux_lem_58 hi).1.mono
    (fun ω ω' h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) (aux_sym_1069.aux_lem_22342 Z)
  let e : (Fin n → ZMod N) × ZMod N ≃ (Fin (n + 1) → ZMod N) :=
    { toFun := fun x => Fin.snoc (α := fun _ => ZMod N) x.1 x.2
      invFun := fun f => (Fin.init f, f (Fin.last n))
      left_inv := fun x => by simp
      right_inv := fun f => by simp }
  refine ⟨fun ω => e (aux_sym_352 E F ω), aux_sym_1069.aux_lem_17925 hu e,
    hEF.mono (fun ω ω' h => congrArg e h) (aux_sym_1069.aux_lem_22342 Z), fun ω a => ?_⟩
  simp [e, aux_sym_352]

end AuxNs4020

theorem aux_lem_5683 (h_step_16495 : AuxNs6703) (h_step_7667 : AuxNs4986) : AuxNs4020 := by
  intro p _ _ W _ n k l θ R t J η δ D L q _ c I u i v hN hP hq aux_sym_5010 hη hI hu hA hk hlk aux_sym_6589 hinj
  have hsub : (c.box i).I ⊆ I := by
    intro x hx
    simp only [Box.I, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [(c.aux_sym_1207 i).1]
      exact hI i (by omega)
    · rw [(c.aux_sym_1207 i).2]
      exact hI (i + 1) (by omega)
  have label : ∀ a, aux_sym_34 (aux_sym_9859 I) ((c.box i).g (v a) • u) := fun a =>
    (hu.smul _).mono fun ω ω' e => ((((c.box i).aux_sym_9758 (v a)).mono hsub).aux_decl_130).2 ω ω' e
  have h_step_48520 : Function.Injective fun a => ((v a : ℤ) : ZMod p) := fun a b h => hinj (by simpa using h)
  have h_step_55273 : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    h_step_48520 ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa only [map_intCast] using h))
  refine ⟨of_nnreal_lem_478 (of_zmod_lem_33 h_step_55273 label 0) _, fun E hE hi => ?_⟩
  obtain ⟨E', h_step_42058, hi', h_step_5807⟩ := AuxNs4020.zmod_eq_lem_119 hE hi
  have hf : auxDef_10189 (fun ω (a : Fin (n + 1)) => aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X a)) ω) (aux_sym_9859 I) := fun ω ω' e => funext fun a => by
    have h := congrFun e ⟨c.name a, hI a (Nat.lt_succ_iff.1 a.2)⟩
    simp only [aux_sym_4713, aux_sym_1850, AuxNs423.X, aux_sym_271, aux_sym_9859] at h ⊢
    rw [h]
  have h_step_311 : AuxNs2909 (fun ω a => E' ω a + aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X a)) ω) := (AuxNs1721.shift h_step_42058 hi' hf).1
  have hi'' : Indep (fun ω a => E' ω a + aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X a)) ω) (aux_sym_9859 I) := (AuxNs1721.shift h_step_42058 hi' hf).2
  have s0 : aux_decl_979 E' i 0 = E := by
    funext ω a
    simp [aux_decl_979, h_step_5807]
  have h_step_51066 : aux_decl_979 (fun ω a => E' ω a + aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X a)) ω) i 0 =
      fun ω a => E ω a + aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X a)) ω := by
    funext ω a
    simp [aux_decl_979, h_step_5807]
  have ht : 0 < t := by linarith [hN.aux_sym_6188.2.1]
  have one := h_step_16495 L (c := fun a => (v a : ℤ)) (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    h_step_48520 h_step_42058 hi' label
  have two := h_step_16495 L (c := fun a => (v a : ℤ)) (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    h_step_48520 h_step_311 hi'' label
  rw [s0] at one
  rw [h_step_51066] at two
  have aux_sym_10973 := dist_sum_le_lem_22 p h_step_55273
    (fun a => aux_sym_1233 L n (aux_decl_979 (fun ω a => E' ω a + aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g (v a) • u)
    (fun a => aux_sym_1233 L n (aux_decl_979 E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0
  have sum := Finset.sum_le_card_nsmul Finset.univ _ (δ + 1 / 2) fun a _ =>
    h_step_7667 L c i (v a) hN hP hq aux_sym_5010 hI hu hA (aux_sym_6589 a) h_step_42058 hi'
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have mid : dist ((k : ℝ≥0)⁻¹ • aux_sym_5944 p (fun a => (v a : ℤ)) (fun a =>
        aux_sym_1233 L n (aux_decl_979 (fun ω a => E' ω a + aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g (v a) • u) 0)
      ((k : ℝ≥0)⁻¹ • aux_sym_5944 p (fun a => (v a : ℤ)) (fun a =>
        aux_sym_1233 L n (aux_decl_979 E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0) ≤ δ + 1 / 2 := by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ aux_sym_6142]
    exact aux_sym_10973.trans sum
  have h2t : 2 / t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ ht (by norm_num)]
    linarith [hN.aux_sym_6188.2.1]
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ ≤ 2 / t + (δ + 1 / 2) + 2 / t := add_le_add (add_le_add (by rw [dist_comm]; exact two) mid) one
    _ ≤ δ + 2 := by linarith

end aux_sym_5167.E.AuxNs6906
