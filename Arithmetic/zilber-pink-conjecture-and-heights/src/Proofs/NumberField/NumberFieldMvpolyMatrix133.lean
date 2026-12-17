import Proofs.NumberField.NumberFieldMvpolyMatrix120
import Proofs.NumberField.NumberFieldMvpolyMatrix121
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq56
import Proofs.Derivation.DerivationMatrixDetEq11

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.AuxNs6461
open Matrix MvPolynomial NumberField aux_sym_6671.AuxNs6498 Subring aux_sym_1752 AuxNs6506
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} (W : aux_sym_1752 D C s K) {p : ℕ} (v : aux_sym_360 p) (j : Fin W.n) (𝓗 : Set (aux_sym_5046 D.n ℚ))

def aux_sym_8306 (Ψ : W.F ≃+* W.F) (β β' : aux_sym_5046 D.n ℚ) : Prop := ∃ σ y y' u u', AuxNs399 v.V σ ∧ C.AuxNs1714 σ y y' u ∧ C.AuxNs1714 σ (aux_sym_79 β y) (aux_sym_79 β' y') u' ∧
  aux_sym_5838 u u' β β' ∧ W.AuxStruct247 σ u Ψ
def aux_sym_3363 : Subring (𝓗 → W.F) where
  carrier := {q | ∀ Ψ (β β' : 𝓗), aux_sym_8306 W v Ψ β β' → Ψ (q β) = q β'}
  mul_mem' := fun u w Ψ β β' h => (map_mul Ψ _ _).trans (congrArg₂ _ (u Ψ β β' h) (w Ψ β β' h))
  one_mem' := fun Ψ _ _ _ => map_one Ψ
  add_mem' := fun u w Ψ β β' h => (map_add Ψ _ _).trans (congrArg₂ _ (u Ψ β β' h) (w Ψ β β' h))
  zero_mem' := fun Ψ _ _ _ => map_zero Ψ
  neg_mem' := fun u Ψ β β' h => (map_neg Ψ _).trans (congrArg _ (u Ψ β β' h))
def aux_sym_2497 : Subring (𝓗 → W.F) := aux_sym_3363 W v 𝓗 ⊓ ⨅ β, (W.aux_sym_5530 (W.S j ⊔ aux_sym_2745 W.F ⊤)).comap (Pi.evalRingHom _ β)
variable {W v j 𝓗} {σ : ℂ ≃+* ℂ} {x x' y y' : aux_sym_3583 D.n ℝ} {u w : ℕ → aux_sym_5046 D.n ℤ} {Ψ : W.F ≃+* W.F} {a a' : W.F} {M M' d e : ℕ}
  {α α' : aux_sym_5046 D.n ℚ} {β β' : 𝓗} {γ : aux_sym_5527 D.n} {q : 𝓗 → W.F} {j' : Fin W.n} {z : ℂ}
theorem aux_sym_3386 : q ∈ aux_sym_2497 W v j 𝓗 ↔ q ∈ aux_sym_3363 W v 𝓗 ∧ ∀ β, q β ∈ W.aux_sym_5530 (W.S j ⊔ aux_sym_2745 W.F ⊤) := and_congr_right' mem_iInf
theorem aux_iff_lem_2094 : z ∈ ringHomSubringComplexDef v ↔ ∀ σ, AuxNs399 v.V σ → σ z = z := by simp [ringHomSubringComplexDef, mem_iInf]
variable (W v) in
def aux_decl_12 : Subfield W.F := { aux_sym_2745 W.F (ringHomSubringComplexDef v) with
  inv_mem' := fun _ ⟨c, m, e⟩ => ⟨c⁻¹, aux_iff_lem_2094.2 fun σ h => (map_inv₀ σ _).trans (congrArg _ (aux_iff_lem_2094.1 m σ h)), e ▸ map_inv₀ _ c⟩ }
theorem aux_lem_32557 (h : C.AuxNs1714 σ x x' w) (h' : C.AuxNs1714 σ y y' u) (c : aux_sym_2711 M (w M) (u M)) (m : 0 < M) (l : M' ∣ M) : aux_sym_2711 M' (w M') (u M') :=
  aux_lem_30736 (aux_lem_22748 h m l) (aux_lem_30736 (aux_sym_9260 l c) (aux_lem_4726 (aux_lem_22748 h' m l)))
theorem aux_lem_2088 {O} (m : a ∈ aux_sym_2745 W.F O) : IsAlgebraic ℤ a := let ⟨c, _, e⟩ := m; e ▸ (aux_sym_1647 c).algHom (algebraMap aux_sym_4014 W.F).toIntAlgHom
theorem aux_mem_lem_1842 (t : Stab v C e 𝓗) (h : aux_sym_8306 W v Ψ β α') : α' ∈ 𝓗 := let ⟨σ, _, _, _, _, a, b, c, d, _⟩ := h; (t _ β.2).2.2 σ _ _ _ _ _ _ a b c d
theorem aux_lem_5196 {r : aux_sym_3583 D.n ℚ} (h : D.aux_sym_905 y *ᵥ (Rat.cast ∘ r) = 0) : aux_sym_2902.aux_sym_8701 D y r := Complex.ofReal_injective.comp_left (by
  have := aux_sym_7961.P.aux_eq_lem_2050 Complex.ofRealHom (ad D.L ℝ y) (aux_sym_8218 r)
  rw [aux_sym_7961.P.aux_eq_lem_10227] at this
  exact this.trans (h.trans (funext fun _ => rfl)))

variable {l N : ℕ} {H : aux_sym_7836.AuxNs4060 s.N l} (A : W.AuxNs5052 H N)
include A
theorem aux_lem_24690 (t : W.AuxStruct247 σ u Ψ) (m : C.AuxNs1714 σ y y' u) (k : AuxNs1460 M) (h : W.aux_sym_8668 σ M (u M) a a') : Ψ a = a' := by
  obtain ⟨b, rfl⟩ := Ψ.surjective a'
  obtain ⟨M', k', n⟩ := A.aux_sym_5190 b
  refine congrArg Ψ (A.ext' ∅ fun x z z' _ e e' => σ.injective ?_)
  have o := mul_pos k.1 k'.1
  obtain ⟨x', w, g, c⟩ := aux_exists_lem_121 m o (k.2.mul_right _) e.1
  exact (h _ _ _ _ g (aux_lem_32557 g m c o (dvd_mul_right _ _)) e).aux_lem_361 ((t.lv M' k' b).2 n _ _ _ _ g (aux_lem_32557 g m c o (dvd_mul_left _ _)) e')
theorem aux_lem_28199 (aux_sym_8472 : auxDef_5913) (k : aux_sym_10430 D D d α) (k' : aux_sym_10430 D D d α') (m : aux_sym_8306 W v Ψ α α') (h : ∀ σ x x' w w' z, AuxNs399 v.V σ → C.AuxNs1714 σ x x' w →
    C.AuxNs1714 σ (aux_sym_79 α x) (aux_sym_79 α' x') w' → aux_sym_5838 w w' α α' → W.aux_sym_9184 x a z → W.aux_sym_9184 x' a' (σ z)) : Ψ a = a' := by
  obtain ⟨σ, y, y', u, u', c, m, m', g, t⟩ := m
  have o : 0 < 3 * d ^ 2 := by have := k.1; positivity
  refine aux_lem_24690 A t m ⟨o, dvd_mul_right _ _⟩ fun x x' w z n b => ?_
  obtain ⟨E, e⟩ := (aux_iff_lem_2089.1 k).2.2.2.2.1
  obtain ⟨E', e'⟩ := (aux_iff_lem_2089.1 k').2.2.2.2.1
  obtain ⟨w', n', g', -⟩ := (aux_sym_8472 D C σ d α x x' w k n).2.2 α' E E' (u' _) 3 k' e e' aux_lem_7786 (aux_lem_30736 (aux_lem_4726 (aux_lem_22748 m' o (dvd_mul_right _ _)))
    (C.wf _ _ _ _ m').2.2.1) (aux_lem_30736 (((aux_sym_8472 D C σ d α y y' u k m).2.1 _ _ _ _ m' g).2.2.2 E E' e e' _ o) (aux_lem_7282 aux_sym_6933 (aux_lem_4726 b)))
  exact h σ x x' w w' z c n n' g'
theorem aux_eq_lem_2578 (f : aux_sym_34 K σ) (t : W.AuxStruct247 σ u Ψ) : ∀ a ∈ W.S j, Ψ a = a := by
  have k : ∀ a, W.κ a ∈ Ψ.toRingHom.eqLocus (.id _) := fun a => let ⟨c, e, _, u⟩ := A.aux_sym_10288 a
    u ▸ t.cs c c (e ▸ (f _ (a : K).2).symm)
  exact (A.aux_sym_9409 (S := Ψ.toRingHom.eqLocus (.id _))).2 ⟨⟨k, t.fx _⟩, by simp, (map_inv₀ Ψ _).trans (congrArg _ (aux_lem_80 k (t.fx _) _))⟩
theorem aux_eq_lem_5069 (k : aux_sym_10430 D D d α) (m : γ ∈ D.aux_sym_5807 3) : ∃ Ψ, aux_sym_8306 W v Ψ α (aux_sym_3395 γ.1 * α) ∧ ∀ a, Ψ a = a := by
  obtain ⟨y, n, -⟩ := A.den ∅
  have g := complex_lem_128 (C := C) (one_mem _) n
  obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (fun _ _ => rfl) g
  obtain ⟨E, e⟩ := (aux_iff_lem_2089.1 k).2.2.2.2.1
  refine ⟨Ψ, ⟨_, _, _, _, fun _ => γ.1, fun _ _ => Iff.rfl, g, ?_, ⟨d, E, γ.1 * E, k.1, e, (aux_eq_lem_7136 _ _).trans (by rw [e, mul_smul_comm]),
    fun _ _ => by simpa using aux_sym_6933⟩, t⟩, fun a => ?_⟩
  · rw [aux_sym_324, aux_lem_12298, aux_eq_lem_2869]; exact complex_lem_128 m (aux_mem_lem_1993 k n)
  obtain ⟨M, o, i⟩ := A.aux_sym_5190 a
  refine aux_lem_24690 A t g o fun x x' w z n b h => ?_
  obtain ⟨δ, f, rfl, c⟩ := (C.one x h.1 _ _).1 n
  exact A.aux_lem_15300 (aux_iff_lem_611.2 ⟨(aux_iff_lem_611.1 f).1, aux_lem_30736 (aux_lem_4726 (c M o.1)) b⟩) i h
theorem aux_le_lem_2004 (m : x ∈ D.X) : ∃ j, W.S j ≤ W.L x := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne x m)
  obtain ⟨T, t, n'⟩ := (C.base 3 three_pos dvd_rfl).1.model.aux_sym_4076 x m
  have i0 := ((A.reg x m i).1 n).1
  obtain ⟨a, k, b, e⟩ := A.aux_sym_5928 T t i i0
  have aux_sym_3759 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 A.fin.2.2.1.ne'
  have f : ∀ P, eval₂ W.κ (W.f i) P ∈ W.L x := aux_lem_80 (fun a => (A.aux_lem_10138 m a).aux_sym_208) fun l => (A.aux_lem_22957 m n l).aux_sym_208
  by_contra! h
  have z : ∀ j, W.ev x ⟨_, f (W.U j)⟩ = 0 := fun j => by_contra fun o => h j (A.aux_eq_lem_11434.ge.trans (A.aux_le_lem_2897 aux_lem_5485 i0
    (fun a => (A.aux_lem_10138 m a).aux_sym_208) (A.aux_decl_130 (aux_lem_28543 m N) aux_sym_3759).aux_sym_208 (fun l => (A.aux_lem_22957 m n l).aux_sym_208) (A.aux_decl_130 (aux_lem_15961 m _) o).aux_sym_208))
  have g : W.aux_sym_9184 x (∏ l ∈ T, W.f i l) (∏ l ∈ T, C.θ 3 x l / C.θ 3 x i) :=
    Finset.prod_hom_rel (r := W.aux_sym_9184 x) (aux_sym_3901 m) fun l _ _ h => (A.aux_lem_22957 m n l).mul h
  have := (e ▸ ((aux_lem_28543 m N).pow a).mul (g.pow k)).aux_lem_361 (aux_lem_26996 m _ fun j _ => eval₂_mul W.κ _ ▸ (aux_lem_15961 m ⟨_, f (b j)⟩).mul (aux_lem_15961 m ⟨_, f (W.U j)⟩))
  simp only [z, mul_zero, Finset.sum_const_zero, Finset.prod_div_distrib, Finset.prod_const] at this
  exact mul_ne_zero (pow_ne_zero _ aux_sym_3759) (pow_ne_zero _ (div_ne_zero n' (pow_ne_zero _ n))) this
theorem aux_ne_zero_lem_661 (k : aux_sym_10430 D D d α) (m : y ∈ D.X) (l : W.S j ≤ W.L y) (l' : W.S j' ≤ W.L (aux_sym_79 α y)) : ∃ z ≠ 0, W.aux_sym_9184 y (W.h (W.i j) j' α) z := by
  obtain ⟨e, u⟩ := A.aux_eq_lem_914 k (W.i j) j'
  obtain ⟨a, b⟩ := (A.val d α k (W.i j) (W.i j')).2 y m
  have n := A.aux_ne_zero_lem_1060 m l
  have g := aux_lem_15961 (aux_mem_lem_1993 k m) ⟨_, l' (A.aux_mem_lem_1720 j')⟩
  exact ⟨_, mul_ne_zero (pow_ne_zero _ (div_ne_zero (A.aux_ne_zero_lem_1060 g.1 l') (mul_ne_zero (pow_ne_zero _ a) n)))
    (g.aux_sym_82 (A.gen j').2.1 (l' (A.aux_sym_9409.1 le_rfl).2.2)), u ▸ ((b n).1.pow e).mul ((A.pull d α k y m _ _).2 g)⟩
theorem aux_sym_8429 (b) (m : a ∈ W.S j) : W.d j b a ∈ W.S j := (A.aux_sym_4369 j).2.2.2.1 b ⟨a, m⟩ ▸ ((W.P j).d b ⟨a, m⟩).2

variable (t : Stab v C e 𝓗)
include t
theorem aux_mem_lem_1978 (β : 𝓗) (m : γ ∈ D.aux_sym_5807 3) : aux_sym_3395 γ.1 * β.1 ∈ 𝓗 := let ⟨_, h, _⟩ := aux_eq_lem_5069 (v := v) A (t _ β.2).1 m; aux_mem_lem_1842 t h
theorem aux_eq_lem_9140 (h : q ∈ aux_sym_3363 W v 𝓗) (m : γ ∈ D.aux_sym_5807 3) (e : β'.1 = aux_sym_3395 γ.1 * β.1) : q β' = q β :=
  let ⟨Ψ, k, i⟩ := aux_eq_lem_5069 (v := v) A (t _ β.2).1 m; (h Ψ β β' (e ▸ k)).symm.trans (i _)
variable (W v 𝓗) in
abbrev aux_sym_995 : Set (aux_sym_3363 W v 𝓗 →+* W.F) := Set.range fun β => (Pi.evalRingHom _ β).comp (aux_sym_3363 W v 𝓗).subtype
theorem aux_lem_7109 (aux_sym_8713 : finsetDef_40) : (aux_sym_995 W v 𝓗).Finite := by
  obtain ⟨E, h⟩ := (aux_sym_8713 D).2.2.1 (p ^ e) 3 aux_lem_7786
  refine ((E.finite_toSet.preimage (f := fun β : 𝓗 => β.1) Subtype.val_injective.injOn).image fun β =>
    (Pi.evalRingHom _ β).comp (aux_sym_3363 W v 𝓗).subtype).subset (Set.range_subset_iff.2 fun β => ?_)
  obtain ⟨α, m, γ, k, u⟩ := h β (t _ β.2).1
  have : aux_sym_3395 γ⁻¹.1 * β.1 = α := by rw [u, ← mul_assoc, ← aux_lem_23664, inv_mul_cancel, Units.val_one, aux_sym_1308, one_mul]
  exact ⟨⟨α, this ▸ aux_mem_lem_1978 A t β (inv_mem k)⟩, m, RingHom.ext fun q => (aux_eq_lem_9140 A t q.2 k u).symm⟩
theorem aux_lem_30542 (l) : (fun β => W.ζ β.1 l / W.ζ 1 (W.i j)) ∈ aux_sym_2497 W v j 𝓗 := aux_sym_3386.2 ⟨fun _ β β' ⟨_, _, _, _, _, _, _, m, k, h⟩ =>
  h.hk _ _ _ _ _ _ (t _ β.2).1 (t _ β'.2).1 m k _ _, fun β => aux_le_lem_8333 A.aux_le_lem_1309 (A.val _ _ (t _ β.2).1 _ _).1⟩
omit t
variable (V : W.AuxNs635 N v)
include V
theorem aux_lem_18398 (h : AuxNs399 v.V σ) : aux_sym_34 K σ := by
  have := A.fin.1
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 V.pr.1.ne_zero
  have al : ∀ a ∈ K, IsAlgebraic ℚ a := fun a m => (IsAlgebraic.of_finite ℚ (⟨a, m⟩ : K)).algHom K.val
  have k : ∀ a ∈ K, a ∈ v.V → σ a = a := fun a m m' => sub_eq_zero.1 (congrArg Subtype.val (aux_lem_465 (a := ⟨_, sub_mem ((h a (al a m)).2 m') m'⟩)
    V.pr.2.2.1.toIsHausdorff fun k => by
      obtain ⟨z, u⟩ := aux_lem_96 V.pr.1.ne_zero V.pr.2.2.2 m m' k
      exact ⟨⟨_, sub_mem ((h _ (al _ (div_mem (sub_mem m (intCast_mem K z)) (pow_mem (natCast_mem K p) k)))).2 u) u⟩,
        Subtype.ext (by simp; field_simp; ring)⟩))
  exact fun a m => (v.V.mem_or_inv_mem a).elim (k a m) fun u => inv_injective ((map_inv₀ σ a).symm.trans (k _ (inv_mem m) u))
theorem aux_mem_lem_2155 (m : a ∈ W.S j ⊔ aux_sym_2745 W.F (ringHomSubringComplexDef v)) : (fun _ => a) ∈ aux_sym_2497 W v j 𝓗 := aux_sym_3386.2 ⟨fun Ψ _ _ ⟨σ, _, _, _, _, c, _, _, _, h⟩ =>
  sup_le (c := Ψ.toRingHom.eqLocus (.id _)) (aux_eq_lem_2578 A (aux_lem_18398 A V c) h) (aux_le_lem_7038 fun z k => h.cs z z (aux_iff_lem_2094.1 k σ c).symm) m,
  fun _ => aux_le_lem_7668 (sup_le_sup_left (aux_le_lem_7153 le_top) _ m)⟩
theorem aux_mem_lem_1044 (reg : auxDef_9754) (b) (m : q ∈ aux_sym_2497 W v j 𝓗) : (fun β => W.d j b (q β)) ∈ aux_sym_2497 W v j 𝓗 := by
  refine aux_sym_3386.2 ⟨fun Ψ β β' h => ?_, fun β => (reg _ _ _ _ W _ H N A j j).1 b _ ((aux_sym_3386.1 m).2 β)⟩
  have k : aux_sym_1806 Ψ.toRingHom fun a => Ψ (W.d j b a) - W.d j b (Ψ a) := ⟨fun _ _ => by simp; ring, fun _ _ => by simp; ring⟩
  obtain ⟨σ, _, _, _, _, c, _, _, _, g⟩ := id h
  have f := aux_eq_lem_2578 (j := j) A (aux_lem_18398 A V c) g
  have l : W.S j ⊔ aux_sym_2745 W.F ⊤ ≤ aux_sym_6806 k := sup_le (fun a u => sub_eq_zero.2 (by rw [f a u, f _ (aux_sym_8429 A b u)])) fun a u => eq_zero_of_ring_hom_lem_10 k (aux_lem_2088 u)
  exact (sub_eq_zero.1 (k.aux_sym_299 (A := ↥(W.S j ⊔ aux_sym_2745 W.F ⊤)) Ψ.injective (fun a => l a.2) (IsIntegral.isAlgebraic ((aux_sym_3386.1 m).2 β)))).trans
    (congrArg _ (m.1 Ψ β β' h))
theorem aux_decl_209 (reg : auxDef_9754) (m : a ∈ W.aux_sym_5530 (W.S j ⊔ aux_sym_2745 W.F ⊤)) (h : ∀ σ y y' u Ψ, AuxNs399 v.V σ → C.AuxNs1714 σ y y' u → W.AuxStruct247 σ u Ψ → Ψ a = a) :
    a ∈ W.S j ⊔ aux_sym_2745 W.F (ringHomSubringComplexDef v) := by
  have aux_sym_2187 : a ∈ W.AuxNs34 3 := aux_iff_lem_75.2 fun γ k => (A.ext fun y z e => (A.aux_iff_lem_818 k e.1).2 (by
    have g := complex_lem_128 (C := C) k e.1
    obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (fun _ _ => rfl) g
    obtain ⟨M, o, i⟩ := A.aux_sym_5190 a
    exact h _ _ _ _ Ψ (fun _ _ => Iff.rfl) g t ▸ (t.lv M o a).2 i _ _ _ _ g aux_sym_6933 e)).symm
  obtain ⟨r, r'⟩ := (reg _ _ _ _ W _ H N A j j).2.2 1 1 aux_lem_5485
  obtain ⟨n, k⟩ := (r' ⊤ r).2.2.2.2 a ⟨aux_sym_2187, aux_le_lem_8333 (sup_le_sup_right le_sup_left _) m⟩
  refine aux_decl_264 (G := AuxNs399 v.V) (fun _ _ => Iff.rfl) (fun σ τ b c x g => (c _ (g.algHom σ.toRingHom.toRatAlgHom)).trans (b x g))
    (fun _ => aux_iff_lem_2094.2) (aux_le_lem_1628 (le_sup_left (a := W.S j) (A.aux_mem_lem_1720 j)) (A.gen j).2.1 le_rfl (le_sup_left (a := W.S j) (A.aux_sym_9409.1 le_rfl).2.2)
      ⟨_, sup_le le_sup_left ((A.aux_sym_2804 _).trans A.aux_le_lem_1309) k⟩) fun σ c => ?_
  obtain ⟨y, o, -⟩ := A.den ∅
  have f := aux_lem_18398 A V c
  obtain ⟨y', u, g, -⟩ := (C.ex 3 σ three_pos dvd_rfl (f _ A.fin.2.1)).1 y o
  obtain ⟨Ψ, t⟩ := A.act _ _ _ _ f g
  exact ⟨Ψ.toRingHom, aux_eq_lem_2578 A f t, fun z => t.cs z _ rfl, h _ _ _ _ _ c g t⟩
include t
theorem aux_mem_lem_455 (j') : (fun β => W.h (W.i j) j' β.1) ∈ aux_sym_2497 W v j 𝓗 := by
  convert eval₂_mem (f := (Pi.constRingHom 𝓗 W.F).comp W.κ) (p := W.U j') (fun _ _ => aux_mem_lem_2155 A V (le_sup_left (a := W.S j) (A.aux_mem_lem_64 _)))
    (aux_lem_30542 A t) using 1
  exact _root_.funext fun β => (eval₂_comp_left (Pi.evalRingHom (fun _ => W.F) β) ((Pi.constRingHom 𝓗 W.F).comp W.κ)
    (fun l β => W.ζ β.1 l / W.ζ 1 (W.i j)) (W.U j')).symm
variable (aux_sym_8713 : finsetDef_40) (aux_sym_8472 : auxDef_5913) (reg : auxDef_9754) (aux_sym_868 : complexDef_492)
include aux_sym_8713 aux_sym_8472 reg aux_sym_868
theorem aux_mem_lem_698 (j') : (∀ a b, (fun β => W.c j j' β.1 a b) ∈ aux_sym_1524 (aux_mem_lem_455 (j := j) A t V j') ∧ (fun β => (W.c j j' β.1)⁻¹ a b) ∈
    aux_sym_1524 (aux_mem_lem_455 (j := j) A t V j')) ∧ ∀ a ∈ W.S j', (fun β => W.π β.1 a) ∈ aux_sym_1524 (aux_mem_lem_455 (j := j) A t V j') := by
  have r := fun β : 𝓗 => let ⟨r, r'⟩ := (reg _ _ _ _ W _ H N A j j').2.2 _ _ (t _ β.2).1; r' ⊤ r
  have h := aux_sym_3386.1 (aux_mem_lem_455 (j := j) A t V j')
  have k : ∀ q ∈ aux_sym_3363 W v 𝓗, (∀ β, q β ∈ W.AuxNs34 (3 * (p ^ e) ^ 2) ⊓ W.aux_sym_5530 (W.S j ⊔ W.pS β.1 (W.S j') ⊔ aux_sym_2745 W.F ⊤)) →
      q ∈ aux_sym_1524 (aux_mem_lem_455 (j := j) A t V j') := fun q m i => by
    have := (aux_lem_7109 A t aux_sym_8713).to_subtype
    obtain ⟨n, o⟩ := mem_of_subring_lem_28 (L := W.aux_sym_5530 (W.S j ⊔ aux_sym_2745 W.F ⊤)) (h := fun b : aux_sym_995 W v 𝓗 => b.1 ⟨_, h.1⟩) (a := fun b => b.1 ⟨q, m⟩)
      (by rintro ⟨_, β, rfl⟩; exact h.2 β) (by
        rintro ⟨_, β, rfl⟩
        obtain ⟨n, o⟩ := (r β).2.2.2.2 _ (i β)
        exact ⟨_, sup_le (le_sup_left.trans aux_le_lem_7668) (inf_le_right.trans (aux_le_lem_8333 A.aux_le_lem_1309)) o⟩)
    exact ⟨n, aux_sym_3386.2 ⟨mul_mem (pow_mem h.1 n) m, fun β => o ⟨_, β, rfl⟩⟩⟩
  have c : ∀ a b, (fun β => W.c j j' β.1 a b) ∈ aux_sym_3363 W v 𝓗 := fun a b Ψ β β' m => aux_lem_28199 A aux_sym_8472 (t _ β.2).1 (t _ β'.2).1 m
    fun σ x x' w w' z c n n' g => (aux_sym_868 _ _ _ _ W _ H N A j j' σ _ _ _ x x' w w' (aux_lem_18398 A V c) (t _ β.2).1 n n' g).2.1 a b z
  refine ⟨fun a b => ⟨k _ (c a b) fun β => ((r β).1 a b).2, k _ (fun Ψ β β' m => ?_) fun β => ((r β).1 a b).1⟩,
    fun a m => k _ (fun Ψ β β' o => aux_lem_28199 A aux_sym_8472 (t _ β.2).1 (t _ β'.2).1 o fun σ x x' w w' z c n n' g f => ?_) fun β => (r β).2.2.2.1 ⟨a, m, rfl⟩⟩
  · exact congrFun₂ ((aux_lem_25977 Ψ.toRingHom (A.hk j j' _ _ (t _ β.2).1).1.lie.1).trans (congrArg _ (Matrix.ext fun a b => c a b Ψ β β' m))) a b
  obtain ⟨Φ, o⟩ := A.act _ _ _ _ (aux_lem_18398 A V c) n'
  exact (A.pull _ _ (t _ β'.2).1 _ (C.wf _ _ _ _ n).2.1 _ _).2 (aux_eq_lem_2578 A (aux_lem_18398 A V c) o a m ▸
    (o.lv 3 aux_lem_7786 a).2 (A.aux_le_lem_10060 dvd_rfl m) _ _ _ _ n' aux_sym_6933 ((A.pull _ _ (t _ β.2).1 _ f.1 _ _).1 f))
theorem aux_lem_29915 (m : y ∈ D.X) (l : W.S j ≤ W.L y) (h : ∀ q ∈ aux_sym_2497 W v j 𝓗, ∀ z, W.aux_sym_9184 y (q β) z → W.aux_sym_9184 y (q β') z)
    (e : aux_sym_79 (D' := D) β.1 y = aux_sym_79 β'.1 y) : β'.1 = β.1 := by
  have k := (t _ β.2).1
  have k' := (t _ β'.2).1
  obtain ⟨j', l'⟩ := aux_le_lem_2004 A (aux_mem_lem_1993 k m)
  obtain ⟨c, c1, c2⟩ := (A.hk j j' _ _ k).2 y m l l'
  obtain ⟨c', aux_sym_10146, aux_sym_10046⟩ := (A.hk j j' _ _ k').2 y m l (e ▸ l')
  obtain ⟨w, aux_sym_6643, aux_sym_3055⟩ := aux_ne_zero_lem_661 A k m l l'
  have u := (aux_mem_lem_698 (j := j) A t V aux_sym_8713 aux_sym_8472 reg aux_sym_868 j').1
  obtain rfl : c = c' := Matrix.ext fun a b => let ⟨n, o⟩ := (u a b).1; mul_left_cancel₀ (pow_ne_zero n aux_sym_6643)
    ((h _ o _ ((aux_sym_3055.pow n).mul (c1 a b))).aux_lem_361 (((h _ (aux_mem_lem_455 A t V j') _ aux_sym_3055).pow n).mul (aux_sym_10146 a b)))
  have i : ∀ a b, (W.c j j' β.1)⁻¹ a b ∈ W.L y := fun a b => let ⟨n, o⟩ := (u a b).2
    aux_le_lem_1628 aux_sym_3055.aux_sym_208 (A.aux_ne_zero_lem_551 k (A.aux_sym_1398 j)) le_rfl (A.aux_decl_130 aux_sym_3055 aux_sym_6643).aux_sym_208 ⟨n, A.aux_le_lem_3901 m l ((aux_sym_3386.1 o).2 β)⟩
  have i' : (of fun a b => W.ev y ⟨_, i a b⟩) * c = 1 := Matrix.ext fun a b => mul_apply.trans <| aux_sym_9184.aux_lem_361
    (aux_lem_26996 m Finset.univ fun r _ => (aux_lem_15961 m ⟨_, i a r⟩).mul (c1 r b)) (by
    rw [← mul_apply, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (A.hk j j' _ _ k).1.lie.1), one_apply, one_apply]
    split_ifs; exacts [aux_sym_3901 m, aux_lem_19101 m])
  have E : W.E j y * aux_decl_38 (β.1⁻¹ * β'.1) = W.E j y := by
    rw [← Matrix.one_mul (W.E j y), ← i', Matrix.mul_assoc _ c, Matrix.mul_assoc, ← c2, Matrix.mul_assoc, ← aux_eq_lem_12289, ← mul_assoc, aux_eq_lem_8832 k,
      one_mul, c2, e, aux_sym_10046]
  obtain ⟨⟨g, o⟩, f, -⟩ := A.fr j y _ (aux_sym_9066 m l)
  have := (aux_sym_8713 D).2.2.2 _ _ (aux_lem_5129 (aux_lem_33225 k) k') (fun r x n => aux_lem_5196 (((f g o).1.2.2.1 _).1 ?_ x n)) fun r n => ?_
  · rw [← one_mul β'.1, ← aux_eq_lem_8832 k, mul_assoc, this, mul_one]
  · rw [show Rat.cast ∘ (_ *ᵥ r) = _ from aux_sym_7961.P.aux_eq_lem_2050 (Rat.castHom ℂ) _ r, mulVec_mulVec, Matrix.map_sub _ (map_sub _), Matrix.mul_assoc, Matrix.mul_sub]
    exact (congrArg (fun x => (g * (x - _)) *ᵥ _) E).trans (by simp)
  have c : ∀ r : ℚ, W.aux_sym_9184 y r r := fun r => by simpa using A.aux_lem_23390 m r
  rw [← mulVec_mulVec, show β'.1 *ᵥ r = β.1 *ᵥ r from funext fun i => Rat.cast_injective ((c _).aux_lem_361 (h (fun β => ((β.1 *ᵥ r) i : ℚ))
    (aux_sym_3386.2 ⟨fun Ψ β β' ⟨_, _, _, _, _, _, a, b, c, _⟩ => (map_ratCast Ψ _).trans
      (congrArg (fun x : aux_sym_3583 D.n ℚ => (x i : W.F)) (((aux_sym_8472 D C _ _ _ _ _ _ (t _ β.2).1 a).2.1 _ _ _ _ b c).2.1 r n).symm), fun β => aux_le_lem_7668 (le_sup_right (a := W.S j)
        ⟨_, trivial, map_ratCast _ _⟩)⟩) _ (c _))), mulVec_mulVec, aux_eq_lem_14076 k, one_mulVec]
theorem aux_decl_321 (m : y ∈ D.X) (l : W.S j ≤ W.L y) (h : ∀ q ∈ aux_sym_2497 W v j 𝓗, ∀ z, W.aux_sym_9184 y (q β) z → W.aux_sym_9184 y (q β') z) :
    ∃ γ ∈ D.aux_sym_5807 3, β'.1 = aux_sym_3395 γ.1 * β.1 := by
  have n := A.aux_ne_zero_lem_1060 m l
  have k := fun (β : 𝓗) l => (A.val _ _ (t _ β.2).1 (W.i j) l).2 y m
  have a := (k β (W.i j)).1
  have b := (k β' (W.i j)).1
  obtain ⟨γ, g, e⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ (aux_mem_lem_1993 (t _ β.2).1 m) _ (aux_mem_lem_1993 (t _ β'.2).1 m)).1
    ⟨_, div_ne_zero (pow_ne_zero W.k b) (pow_ne_zero W.k a), funext fun i => by
      have := (h _ (aux_lem_30542 A t i) _ ((k β i).2 n).1).aux_lem_361 ((k β' i).2 n).1
      rw [Pi.smul_apply, smul_eq_mul]; field_simp at this ⊢; linear_combination -this⟩
  exact ⟨γ, g, aux_lem_29915 (β := ⟨_, aux_mem_lem_1978 A t β g⟩) A t V aux_sym_8713 aux_sym_8472 reg aux_sym_868 m l (fun q o z => 
    (aux_eq_lem_9140 (β' := ⟨_, aux_mem_lem_1978 A t β g⟩) A t o.1 g rfl).symm ▸ h q o z)
    (by rw [e, ← aux_eq_lem_2869, ← aux_lem_12298])⟩
omit A t V aux_sym_8713 aux_sym_8472 reg aux_sym_868 in
structure aux_sym_1097 (Q : Subring (𝓗 → W.F)) (μ : ↥(W.S j ⊔ aux_sym_2745 W.F (ringHomSubringComplexDef v)) →+* Q) (G : Fin (C.r 3) → Q) : Prop where
  mu : ∀ a β, (μ a).1 β = a
  aux_sym_4369 : μ.Etale ∧ μ.Finite
  g : ∀ l β, (G l).1 β = W.ζ β l / W.ζ 1 (W.i j)
  sp : Ideal.span (Set.range G) = ⊤
  d : ∀ b, ∀ q ∈ Q, (fun β => W.d j b (q β)) ∈ Q
  h : ∀ j', ∃ m : (fun β => W.h (W.i j) j' β.1) ∈ Q, (∀ a b, (fun β => W.c j j' β.1 a b) ∈ aux_sym_1524 m ∧ (fun β => (W.c j j' β.1)⁻¹ a b) ∈ aux_sym_1524 m) ∧
    ∀ a ∈ W.S j', (fun β => W.π β.1 a) ∈ aux_sym_1524 m
  pr : ∀ I : Ideal Q, I.IsPrime → ∃ β, ∀ q : Q, q.1 β = 0 → q ∈ I
  pt : ∀ y ∈ D.X, W.S j ≤ W.L y → (∀ (q : Q) β, q.1 β ∈ W.L y) ∧ ∀ z : Q →+* ℂ, W.aux_sym_3628 y (z.comp μ) →
    ∃ β : 𝓗, ∀ β' : 𝓗, (∀ q : Q, W.aux_sym_9184 y (q.1 β') (z q)) ↔ ∃ γ ∈ D.aux_sym_5807 3, β'.1 = aux_sym_3395 γ.1 * β
theorem aux_sym_2003 (aux_sym_5310 : derivationRingHomDef_4) (aux_sym_10972 : derivationPolyRingHomDef) (pt : AuxNs189) : ∃ Q μ G, aux_sym_1097 (W := W) (v := v) (j := j) (𝓗 := 𝓗) Q μ G := by
  have := (aux_lem_7109 A t aux_sym_8713).fintype
  let μ : ↥(W.S j ⊔ aux_sym_2745 W.F (ringHomSubringComplexDef v)) →+* aux_sym_2497 W v j 𝓗 := ((Pi.constRingHom 𝓗 W.F).comp (Subring.subtype _)).codRestrict _ fun a => aux_mem_lem_2155 A V a.2
  let pr : aux_sym_995 W v 𝓗 → aux_sym_2497 W v j 𝓗 →+* W.F := fun b => b.1.comp (inclusion inf_le_left)
  have e : ∀ b, (pr b).comp μ = Subring.subtype _ := by rintro ⟨_, β, rfl⟩; rfl
  have i : ∀ q, (∀ b, pr b q = 0) → q = 0 := fun q h => Subtype.ext (_root_.funext fun β => h ⟨_, β, rfl⟩)
  have aux_sym_10120 : ∀ b q, pr b q ∈ W.aux_sym_5530 (W.S j ⊔ aux_sym_2745 W.F ⊤) := by rintro ⟨_, β, rfl⟩ q; exact (aux_sym_3386.1 q.2).2 β
  have c : ∀ q n, (aux_decl_406 (pr · q)).coeff n ∈ W.S j ⊔ aux_sym_2745 W.F (ringHomSubringComplexDef v) := fun q n => aux_decl_209 A V reg (aux_mem_lem_602 (aux_sym_10120 · q) n) fun σ y y' u Ψ a b g => by
    suffices h : ∀ b : aux_sym_995 W v 𝓗, Ψ.toRingHom.comp b.1 ∈ aux_sym_995 W v 𝓗 from coeff_eq_of_ring_hom_lem_4 (f := Ψ.toRingHom) (φ := fun b => ⟨_, h b⟩)
      (fun _ _ e => Subtype.ext (RingHom.ext fun q => Ψ.injective (RingHom.congr_fun (congrArg Subtype.val e) q))) (fun _ => by rfl) n
    rintro ⟨_, β, rfl⟩
    obtain ⟨x, w, m, -⟩ := aux_exists_lem_121 b three_pos dvd_rfl (aux_mem_lem_1993 (t _ β.2).1 (C.wf _ _ _ _ b).1)
    obtain ⟨β', -, k, rfl⟩ := (aux_sym_8472 D C _ _ _ _ _ _ (t _ β.2).1 b).1 _ _ m
    have o : aux_sym_8306 W v Ψ β β' := ⟨_, _, _, _, _, a, b, m, k, g⟩
    exact ⟨⟨β', aux_mem_lem_1842 t o⟩, RingHom.ext fun q => (q.2 Ψ β ⟨β', _⟩ o).symm⟩
  have dt : ∀ a b, W.d j a ((W.P j).t b) = if a = b then 1 else 0 := fun a b => by
    rw [← (A.aux_sym_4369 j).2.2.2.1, ((A.aux_sym_4369 j).2.1.dt a b).1]; split_ifs <;> rfl
  have aux_sym_6987 : ∀ b, ∀ a ∈ aux_decl_12 W v, W.d j b a = 0 := fun b a m => eq_zero_of_ring_hom_lem_10 (of_derivation_lem_217 _) (aux_lem_2088 m)
  have e0 := eval_le_of_derivation_subring_lem aux_sym_5310 (aux_decl_12 W v) (A.aux_sym_4369 j).1 dt aux_sym_6987
  have aux_sym_4369 := aux_sym_10972 _ _ _ _ μ pr _ _ _ _ (aux_decl_12 W v) _ e0 dt aux_sym_6987 e i (fun b q => ⟨⟨_, aux_mem_lem_1044 A V reg b q.2⟩, by rintro ⟨_, β, rfl⟩; rfl⟩)
    fun q => (aux_decl_80 e i c q).imp fun _ h => h.1
  have aux_sym_638 : ∀ y (z : aux_sym_2497 W v j 𝓗 →+* ℂ), W.aux_sym_3628 y (z.comp μ) → ∃ β, ∀ q, W.aux_sym_9184 y (q.1 β) (z q) := fun y z h => by
    obtain ⟨⟨_, β, rfl⟩, k⟩ := aux_sym_196 e i c h.le (fun b q => A.aux_le_lem_3901 h.aux_sym_208 (le_sup_left.trans h.le) (aux_sym_10120 b q)) (W.ev y) z (h.aux_lem_361 (aux_sym_9066 h.aux_sym_208 _))
    exact ⟨β, fun q => ⟨h.aux_sym_208, _, (k q).symm⟩⟩
  refine ⟨_, μ, fun l => ⟨_, aux_lem_30542 A t l⟩, fun _ _ => rfl, aux_sym_4369, fun _ _ => rfl, by_contra fun n => ?_, fun b _ => aux_mem_lem_1044 A V reg b,
    fun j' => ⟨_, aux_mem_lem_698 A t V aux_sym_8713 aux_sym_8472 reg aux_sym_868 j'⟩, fun I h => let ⟨⟨_, β, rfl⟩, k⟩ := aux_sym_168 i I h; ⟨β, k⟩,
    fun y m l => ⟨fun q β => A.aux_le_lem_3901 m l ((aux_sym_3386.1 q.2).2 β), fun z h => let ⟨β, k⟩ := aux_sym_638 y z h; ⟨β, fun β' => ⟨fun k' =>
      aux_decl_321 A t V aux_sym_8713 aux_sym_8472 reg aux_sym_868 m l fun q o w f => (k ⟨q, o⟩).aux_lem_361 f ▸ k' ⟨q, o⟩, fun ⟨γ, g, f⟩ q => (aux_eq_lem_9140 A t q.2.1 g f).symm ▸ k q⟩⟩⟩⟩
  have h_step_24209 : ∀ y ∈ D.X, aux_sym_2745 W.F (ringHomSubringComplexDef v) ≤ W.L y := fun y m => aux_le_lem_7038 fun c _ => (A.aux_lem_23390 m c).aux_sym_208
  obtain ⟨x, m, -⟩ := A.den ∅
  obtain ⟨z, a, b⟩ := null (k := aux_decl_12 W v) (f := μ.comp (inclusion le_sup_right)) (aux_sym_4369.2.finiteType.comp (by
    have := (of_ring_hom_lem_192 e0).comp (RingHom.finiteType_algebraMap.2 (inferInstance : Algebra.FiniteType (aux_decl_12 W v).toSubring _))
    rwa [algebraMap_eq, eval₂Hom_comp_C] at this)) ((W.ev x).comp (inclusion (h_step_24209 x m))) n
  have a' : ∀ y ∈ D.X, W.aux_sym_3628 y ((z.comp μ).comp (inclusion le_sup_right)) := by
    rintro y o ⟨_, c, r, rfl⟩
    exact ((A.aux_lem_23390 m c).2.2.symm.trans (RingHom.congr_fun a ⟨_, c, r, rfl⟩).symm) ▸ A.aux_lem_23390 o c
  obtain ⟨y, o⟩ := ((pt _ _ _ _ W _ H N A j).2.1 ((z.comp μ).comp (inclusion le_sup_left))).1.2 fun ⟨_, _⟩ r f => by
    obtain ⟨c, g, -, g'⟩ := A.aux_sym_10288 r
    subst f
    exact (a' x m ⟨_, c, aux_iff_lem_2094.2 fun σ h => aux_lem_18398 A V h c.1 (g ▸ (r : K).2), g'.symm⟩).aux_lem_361 (A.aux_lem_10138 m r)
  obtain ⟨β, k⟩ := aux_sym_638 y z (o.aux_decl_213 (a' y o.aux_sym_208))
  refine (C.base 3 three_pos dvd_rfl).1.model.ne _ (aux_mem_lem_1993 (t _ β.2).1 o.aux_sym_208) (_root_.funext fun l => ?_)
  obtain ⟨f, g⟩ := (A.val _ _ (t _ β.2).1 (W.i j) l).2 y o.aux_sym_208
  have n := A.aux_ne_zero_lem_1060 o.aux_sym_208 o.le
  exact (div_eq_zero_iff.1 (((g n).1.aux_lem_361 (k ⟨_, aux_lem_30542 A t l⟩)).trans (b _ (Ideal.subset_span ⟨l, rfl⟩)))).resolve_right
    (mul_ne_zero (pow_ne_zero _ f) n)
omit A t V
theorem aux_sym_3795 (aux_sym_5310 : derivationRingHomDef_4) (aux_sym_10972 : derivationPolyRingHomDef) (pt : AuxNs189) : aux_sym_10331 := fun _ _ _ _ W _ _ _ A _ _ _ V j _ 𝓗 t => by
  obtain ⟨Q, μ, G, h⟩ := aux_sym_2003 (j := j) A t V aux_sym_8713 aux_sym_8472 reg aux_sym_868 aux_sym_5310 aux_sym_10972 pt
  refine ⟨Q, μ, G, h.mu, h.aux_sym_4369.1, h.aux_sym_4369.2, h.g, h.sp, fun j' => ?_, h.pr, h.pt⟩
  obtain ⟨m, k, -⟩ := h.h j'
  obtain ⟨n, o⟩ := mem_of_subring_lem_28 (a := fun x : Bool × _ × _ => fun β : 𝓗 => (bif x.1 then W.c j j' β else (W.c j j' β)⁻¹) x.2.1 x.2.2) (fun _ => m)
    fun | (true, a, b) => (k a b).1 | (false, a, b) => (k a b).2
  exact ⟨n, of fun a b => ⟨_, o (true, a, b)⟩, of fun a b => ⟨_, o (false, a, b)⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩

end aux_sym_6671.aux_sym_2206.AuxNs6461
