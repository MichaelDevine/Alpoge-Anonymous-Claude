import Proofs.Matrix.MatrixLinearMapComplex22
import Proofs.Matrix.MatrixSubmoduleLinearMapEq49
import Proofs.Polynomial.PolyMatrixDetLe20

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.H.AuxNs1125
open aux_sym_6671 aux_sym_6671.L AuxNs1671 AuxNs1671.L AuxNs1671.AuxNs6218 Matrix
open aux_sym_6671.aux_sym_2902.aux_sym_6279 (aux_sym_5035 linearMapDef_122 aux_sym_1815 aux_eq_lem_15698)
open aux_sym_6671.aux_sym_2902.aux_sym_5562 (mono aux_sym_294)
open aux_sym_6671.aux_sym_2902.AuxNs2056 (aux_sym_74 eq_of_linear_map_lem_29 aux_eq_lem_10359 aux_sym_5009)
open aux_sym_4729 (aux_sym_6058 A AuxStruct114 aux_sym_8270 aux_sym_2788)
open aux_sym_9078 (AuxNs196 aux_sym_6975 aux_sym_345 aux_sym_8668)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r R : ℕ} {B : AuxNs6218 g} {F : ℕ → ℕ}

theorem aux_sym_3 {n : ℕ} (γ : aux_sym_5527 n) (U : aux_sym_5898 n) : (U.map (aux_sym_5088 γ).mulVecLin).map (aux_sym_5088 γ⁻¹).mulVecLin = U := by
  rw [← Submodule.map_comp, ← mulVecLin_mul, show aux_sym_5088 γ⁻¹ * aux_sym_5088 γ = 1 from (aux_eq_lem_10532 (R := ℚ) γ).2, mulVecLin_one, Submodule.map_id]
theorem inj {n : ℕ} (γ : aux_sym_5527 n) : Function.Injective (aux_sym_5088 γ).mulVecLin := LinearMap.ker_eq_bot.1
  ((aux_sym_3 γ _).symm.trans (by rw [LinearMap.le_ker_iff_map.1 le_rfl, Submodule.map_bot]))

theorem submodule_le_lem_20 {G : ℕ} (γ : aux_sym_9078.aux_sym_5458 G) {𝔩 h_step_24355 : aux_sym_9078.Lie G} (c : aux_sym_8668 (aux_sym_345 γ.1) 𝔩 h_step_24355) (h : 𝔩.toSubmodule ≤ Submodule.span ℚ
    {A ∈ 𝔩 | ∃ C : AuxNs196 G ℤ, (∀ i j, |C i j| ≤ R) ∧ aux_sym_345 C = aux_sym_345 γ.1 * A * aux_sym_345 γ⁻¹.1}) :
    h_step_24355.toSubmodule ≤ Submodule.span ℚ {A ∈ h_step_24355 | ∃ C : AuxNs196 G ℤ, (∀ i j, |C i j| ≤ R) ∧ A = aux_sym_345 C} := fun A hA => by
  have e : aux_sym_345 γ.1 * aux_sym_345 γ⁻¹.1 = 1 := by
    rw [← aux_sym_2832.aux_sym_2869, mul_inv_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have h1 := h ((aux_sym_2832.aux_lem_2776 γ c A).1 hA)
  rw [← aux_sym_2832.aux_eq_lem_16242, inv_inv] at h1
  have e' : A = aux_sym_345 γ.1 * (aux_sym_345 γ⁻¹.1 * A * aux_sym_345 γ.1) * aux_sym_345 γ⁻¹.1 := by
    simp only [← Matrix.mul_assoc, e, Matrix.one_mul]
    rw [Matrix.mul_assoc, e, Matrix.mul_one]
  rw [e']
  generalize aux_sym_345 γ⁻¹.1 * A * aux_sym_345 γ.1 = X at h1
  induction h1 using Submodule.span_induction with
  | mem X h =>
    obtain ⟨h1, C, c1, c2⟩ := h
    exact Submodule.subset_span ⟨by rw [aux_sym_2832.aux_eq_lem_16242]; exact (c X).1 h1, C, c1, c2.symm⟩
  | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact zero_mem _
  | add X Y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
  | smul t X _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ t hx

theorem aux_sym_373 {n : ℕ} (aux_sym_8675 : aux_sym_6058 R) (hg : g ≤ R) (hn : n ≤ R) : n.factorial * ((g + g) * (g + g) * (R * R)) ^ n ≤ A 9 R :=
  have a := aux_sym_4729.AuxNs4961.ad (j := 0) aux_sym_8675 hg hg
  aux_sym_4729.AuxNs4961.up (aux_sym_4729.AuxNs4961.aux_sym_255 (j := 4) aux_sym_8675 (aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675 (aux_sym_4729.AuxNs4961.aux_sym_151 hn)) (aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 (aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 (aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 a a)
    (aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 (aux_sym_4729.AuxNs4961.aux_sym_151 le_rfl) (aux_sym_4729.AuxNs4961.aux_sym_151 le_rfl))) (aux_sym_4729.AuxNs4961.aux_sym_151 hn)))

theorem of_submodule_lem_31 (a : AuxStruct182) (s : aux_sym_8460 B R) (l : g ≤ R) {𝔩 : aux_sym_9078.Lie (g + r)} (p : ∀ A ∈ 𝔩, aux_sym_2832.auxDef_2505 A)
    (h : 𝔩.toSubmodule ≤ Submodule.span ℚ {A ∈ 𝔩 | ∃ C : AuxNs196 (g + r) ℤ, (∀ i j, |C i j| ≤ R) ∧ A = aux_sym_345 C}) :
    aux_sym_2902.AuxNs4273 (aux_decl_220 B 𝔩) (A 9 R) := by
  obtain ⟨b, ρ, m⟩ := eq_of_linear_map_lem_29 B.aux_sym_10830
  intro w hw
  obtain ⟨C, c1, c2⟩ := (aux_iff_lem_1789 a p).1 hw
  have aux_sym_10146 := h c1
  have k : aux_sym_2832.aux_sym_8626 C ∈ (Submodule.span ℚ {x ∈ aux_decl_220 B 𝔩 | ∃ a, x = aux_sym_7755 a ∧ ∀ i, |a i| ≤ (A 9 R : ℕ)}).map B.ρ := by
    clear c1 c2
    induction aux_sym_10146 using Submodule.span_induction with
    | mem C h =>
      obtain ⟨h1, Z, aux_sym_7014, rfl⟩ := h
      obtain ⟨u, hu⟩ := (B.aux_sym_10830.2.1 _).1 (aux_lem_24740 a (p _ h1))
      obtain ⟨t, rfl⟩ := (B.aux_sym_10830.2.2.1 u).2 ⟨aux_sym_2832.aux_sym_8626 Z, hu⟩
      refine ⟨_, Submodule.subset_span ⟨(aux_iff_lem_1789 a p).2 ⟨_, h1, hu.symm⟩, t, rfl, fun j => ?_⟩, hu⟩
      have e : aux_sym_74 ℤ b t = aux_sym_2832.aux_sym_8626 Z := aux_sym_5009 (by rw [aux_eq_lem_10359, ← ρ]; exact hu)
      have q (t : aux_sym_3583 B.aux_sym_9779.n ℤ) (p : aux_sym_6975 g × aux_sym_6975 g) : (of (fun (p : aux_sym_6975 g × aux_sym_6975 g) j => b j p.1 p.2) *ᵥ t) p = aux_sym_74 ℤ b t p.1 p.2 :=
        (Finset.sum_congr rfl fun j _ => mul_comm (b j p.1 p.2) (t j)).trans (T.sum_eq_lem_97 b t p.1 p.2).symm
      refine (T.aux_sym_6920 (X := R) (M := of fun (p : aux_sym_6975 g × aux_sym_6975 g) j => b j p.1 p.2) (fun t z => m.inj ((Matrix.ext fun p p' =>
        (q t (p, p')).symm.trans (congrFun z _)).trans (map_zero _).symm)) (fun p j => T.aux_le_lem_3621 s ρ j p.1 p.2)
        (fun p => by rw [q, e]; exact aux_sym_7014 _ _) j).trans (Int.ofNat_le.2 ?_)
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
      exact aux_sym_373 s.1.1 l s.2.1.2.1.1
    | zero => exact zero_mem _
    | add X Y _ _ hx hy => exact add_mem hx hy
    | smul t X _ hx => exact Submodule.smul_mem _ t hx
  obtain ⟨w', h1, h2⟩ := k
  exact B.aux_sym_10830.1 (h2.trans c2) ▸ h1

theorem aux_lem_2325 {D D' E : AuxStruct54} (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) {V : aux_sym_5898 D.n} {X : ℕ} (o : 1 ≤ X) (h : aux_sym_2902.AuxNs4273 V X) :
    aux_sym_2902.AuxNs4273 (aux_sym_6869 (e ∘ .inl) V) X := fun z u => by
  obtain ⟨a, b, rfl⟩ := aux_sym_1815 e z
  have m : ∀ a b, aux_sym_5035 e a b ∈ aux_sym_6869 (e ∘ .inl) V ↔ a ∈ V := fun a b => by
    show aux_sym_2902.aux_sym_297 e a b ∘ (e ∘ .inl) ∈ V ↔ _
    rw [aux_sym_6641]
  let W := (Submodule.span ℚ {x ∈ aux_sym_6869 (e ∘ .inl) V | ∃ a, x = aux_sym_7755 a ∧ ∀ i, |a i| ≤ X}).comap (linearMapDef_122 ℚ e)
  have k : ∀ (a : aux_sym_3583 D.n ℤ) (b : aux_sym_3583 D'.n ℤ), aux_sym_7755 a ∈ V → (∀ i, |a i| ≤ X) → (∀ i, |b i| ≤ X) → (aux_sym_7755 a, aux_sym_7755 b) ∈ W :=
    fun a b aux_sym_5336 aux_sym_5555 aux_sym_3657 => Submodule.subset_span ⟨(m _ _).2 aux_sym_5336, aux_sym_5035 e a b, by rw [aux_eq_lem_15698]; rfl, (T.aux_lem_18046 (|·| ≤ (X : ℤ))).2 ⟨aux_sym_5555, aux_sym_3657⟩⟩
  have z0 : ∀ n, aux_sym_7755 (0 : aux_sym_3583 n ℤ) = 0 := fun _ => funext fun _ => Int.cast_zero
  have aux_sym_5336 : (a, 0) ∈ W := aux_sym_294 (W := W.comap (LinearMap.inl ℚ _ _)) h (fun a p r => by
    have := k a 0 p r (by simp)
    rw [z0] at this
    exact this) ((m _ _).1 u)
  have aux_sym_3657 : (0, b) ∈ W := (Submodule.span_le (p := W.comap (LinearMap.inr ℚ _ _))).2 (by
    rintro _ ⟨i, rfl⟩
    have := k 0 (Pi.single i 1) (by simp [z0]) (by simp) (fun j => by rw [Pi.single_apply]; split_ifs <;> simp [o])
    rw [z0, show aux_sym_7755 (Pi.single i 1) = Pi.single i 1 from funext fun j => by simp [aux_sym_7755, Pi.single_apply]] at this
    simpa using this) ((Pi.basisFun ℚ _).mem_span b)
  have := add_mem aux_sym_5336 aux_sym_3657
  simp only [Prod.mk_add_mk, add_zero, zero_add] at this
  exact this

theorem aux_le_lem_9593 (x : AuxStruct44) (aux_sym_10448 : aux_sym_4729.AuxNs4685.auxDef_5249) (g : AuxStruct114 F) (re : aux_sym_4729.auxDef_12687 F) {E : AuxStruct54} (s : aux_sym_2788 E R) {U V : aux_sym_5898 E.n} {y} (n : E.aux_sym_5787 U y)
    (n' : E.aux_sym_5787 V y) {N N' : ℕ} (d : E.AuxNs313 U N) (d' : E.AuxNs313 V N') (l : N ≤ F^[5] R) (l' : N' ≤ F^[5] R) :
    ∃ m ≤ F^[7 + 1] R, E.AuxNs313 (U ⊓ V) m := by
  obtain ⟨γ, hγ, r⟩ := (re E R s).1 y n.1
  have aux_sym_1524 := (((x.lv E 3).1 γ).1 hγ).1
  have b : aux_sym_6058 (F^[5] R) := le_trans s.1 (aux_le_lem_8743 g (Nat.zero_le 5) R)
  have k : ∀ U N, E.aux_sym_5787 U y → E.AuxNs313 U N → N ≤ F^[5] R → aux_sym_2902.AuxNs4273 (U.map (aux_sym_5088 γ).mulVecLin) (F^[6] R) := fun U N n d l => by
    have n' := (aux_sym_122.aux_sym_79 x.lv x.aux_sym_6849 aux_sym_1524 n).1
    obtain ⟨v, aux_sym_6589⟩ := ((x.aux_sym_10256 E _ _ n').2.1 N).1 (aux_sym_122.aux_lem_17073 aux_sym_1524 d)
    have v0 : F (F R) * N ^ 2 ≤ F^[6] R := AuxNs1666.aux_sym_212 g s.1 (j := 5) (aux_sym_4729.AuxNs4961.aux_sym_255 b (aux_sym_4729.AuxNs4961.aux_sym_151 (aux_le_lem_8743 g (m := 2) (by decide) R))
      (aux_sym_4729.AuxNs4961.aux_sym_9569 (j := 0) b l (aux_sym_4729.AuxNs4961.aux_sym_2745 b (by decide))))
    exact aux_sym_2902.aux_sym_463.aux_sym_5684 aux_sym_6589 n' fun i => Submodule.subset_span ⟨(aux_sym_6589.2 _).1, _, rfl, fun j => by
      rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
      exact ((re E _ (AuxNs1666.aux_lem_30134 s (aux_lt_lem_777 g R).le)).2.1 _ _ N v r n' aux_sym_6589 j i).trans (by exact_mod_cast v0)⟩
  have s1 := ((AuxNs1666.aux_sym_8008 aux_sym_10448 g s (j := 6) (by decide) (k U N n d l)).2 _ (k V N' n' d' l')).1
  obtain ⟨m, m1, aux_sym_1112⟩ := (AuxNs1666.aux_sym_8008 aux_sym_10448 g s (j := 7) (by decide) s1).1 _ (aux_lem_24833 (aux_sym_122.aux_sym_79 x.lv x.aux_sym_6849 aux_sym_1524 n).1 (aux_sym_122.aux_sym_79 x.lv x.aux_sym_6849 aux_sym_1524 n').1)
  refine ⟨m, m1, ?_⟩
  have := aux_sym_122.aux_lem_17073 (((x.lv E 3).1 _).1 (inv_mem hγ)).1 aux_sym_1112
  rwa [← Submodule.map_inf _ (inj γ), aux_sym_3] at this

theorem aux_eq_lem_2036 (a : AuxStruct182) (tr : auxDef_6380) {γ} (i : aux_sym_2832.AuxNs3229 γ) {x : B.P r} (m : x ∈ B.X r) {𝔩 h_step_24355} (n : aux_sym_2832.aux_sym_5787 𝔩 x.1) (c : aux_sym_8668 (aux_sym_345 γ.1) 𝔩 h_step_24355) :
    aux_sym_2832.aux_sym_5355 (h_step_24355 ⊓ aux_sym_6 g r) (aux_sym_9078.aux_sym_47 γ.1 x.1) = aux_sym_2832.aux_sym_5355 (𝔩 ⊓ aux_sym_6 g r) x.1 := by
  obtain ⟨η, -, -, -, h⟩ := (tr g r B).1 γ i 1 (one_mem _)
  obtain ⟨l', c', e, -, h⟩ := h (𝔩, ⊥)
  obtain ⟨n', -, -, h, -⟩ := h x ⟨n, aux_lem_18342 (aux_lem_4089 m)⟩
  obtain rfl : h_step_24355 = l'.1 := LieSubalgebra.ext _ _ fun A => (aux_sym_2832.aux_lem_2776 γ c A).trans (aux_sym_2832.aux_lem_2776 γ c' A).symm
  have e : l'.2 = ⊥ := e.trans (Submodule.map_bot _)
  rw [aux_eq_lem_13396 a n'.1.2.1, aux_eq_lem_13396 a (l := (𝔩, ⊥)) n.2.1] at h
  simp only [aux_sym_4565, e, bot_inf_eq, aux_eq_zero_lem_1497, add_zero] at h
  exact h

theorem aux_mem_lem_1281 (a : AuxStruct182) (d : auxDef_4049) {l : B.L r} {x} (h : aux_sym_7570 l x) : B.aux_decl_311 x ∈ aux_sym_4713 (aux_sym_4565 l) := by
  refine aux_eq_lem_7561.ge ⟨h.2.2.2, aux_iff_lem_2020.2 ?_⟩
  have s : aux_sym_2832.aux_sym_7288.aux_sym_9860 (⊥ : aux_sym_2832.Sub r) := fun S u => by rw [(Submodule.mem_bot _).1 u]; exact isSymm_zero
  have k : aux_sym_2832.aux_sym_2974 ⊥ x.1 ≤ l.1 := sup_le (((a.l.fld_1691 g r).2.2 _ h.1.1).2.1 _ h.1.2.2) (LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, u, rfl⟩
    rw [(Submodule.mem_bot _).1 u]
    simp))
  rw [aux_sym_8685]
  exact aux_sym_2070.2 ((aux_eq_lem_11440 a d s h.1.1).ge.trans (aux_le_lem_2257 k)) (aux_lem_32166 (aux_mem_lem_2124 h.1.1)).2.2

theorem aux_decl_344 (a : AuxStruct182) (y : AuxStruct44) (d : auxDef_4049) (tr : auxDef_6380) (aux_sym_10448 : aux_sym_4729.AuxNs4685.auxDef_5249) : auxDef_7374 := fun F aux_sym_8744 re g r B R l x s aux_sym_8265 ad sz => by
  obtain ⟨⟨γ₀, i₀, sp⟩, N, aux_sym_10678, N2⟩ := sz
  have n : aux_sym_5787 l x := ⟨ad.1.aux_sym_9307 a.l, aux_lem_4423 ad.2⟩
  have m : x ∈ B.X r := aux_mem_lem_1638 ad.1.1 ad.2.1
  obtain ⟨h_step_565, aux_sym_1524, -, t1, t2⟩ := (tr g r B).1 γ₀ i₀ 1 (one_mem _)
  obtain ⟨l', c, e, -, t2⟩ := t2 l
  obtain ⟨n', aux_sym_7403, w', md', -⟩ := t2 x n
  have h_step_54024 : aux_sym_6671.auxDef_4889 B.E.L B.E.y₀ h_step_565⁻¹ :=
    (((y.lv B.E 1).1 _).1 (inv_mem (((y.lv B.E 1).1 _).2 ⟨aux_sym_1524, fun i j => by simp⟩))).1
  obtain ⟨f1, f2, -⟩ := aux_eq_lem_16618 a d n'
  have fx : ∀ z ∈ B.X r, aux_sym_47 h_step_565⁻¹ (B.aux_decl_311 (aux_sym_192 γ₀ 1 z)) = B.aux_decl_311 z := fun z u => by rw [(t1 z u).2, AuxNs1666.aux_sym_5436]
  obtain ⟨u1, aux_sym_8753, aux_sym_10939⟩ := aux_sym_122.aux_sym_79 y.lv y.aux_sym_6849 h_step_54024 f1
  have u4 := aux_sym_122.aux_mem_lem_127 (γ := h_step_565⁻¹) (aux_mem_lem_1281 a d (aux_sym_7403 ad))
  rw [fx x m] at u1 aux_sym_8753 aux_sym_10939 u4
  have ul : (aux_sym_4565 l').map (aux_sym_5088 h_step_565⁻¹).mulVecLin ≤ l.2 := (Submodule.map_mono (inf_le_left.trans e.le)).trans (aux_sym_3 h_step_565 _).le
  have aux_sym_3644 := s.2.2.1
  have aux_sym_8261 := (aux_sym_6636 B.aux_sym_10405).aux_sym_9307 n'.2.1 (V := aux_decl_220 B l'.1) (by rw [aux_sym_8685]; exact (aux_eq_lem_559 a d n'.1).1)
  obtain ⟨N', aux_sym_1090, M2⟩ := (AuxNs1666.aux_sym_8008 aux_sym_10448 aux_sym_8744 aux_sym_3644 le_rfl (aux_lem_2325 B.e (le_trans (by decide) (le_trans aux_sym_3644.1 (aux_le_lem_8743 aux_sym_8744 (Nat.zero_le 4) R)))
    (mono (of_submodule_lem_31 a s (Nat.le_of_add_right_le aux_sym_8265) n'.1.2.1 (submodule_le_lem_20 γ₀ c sp)) ((aux_sym_8744.le R).trans (aux_le_lem_8743 aux_sym_8744 (m := 1) (by decide) R))))).1 _ aux_sym_8261
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := aux_le_lem_9593 y aux_sym_10448 aux_sym_8744 re aux_sym_3644 n'.2 aux_sym_8261 (e ▸ aux_sym_122.aux_lem_17073 aux_sym_1524 N2) M2 (aux_sym_10678.trans (aux_le_lem_8743 aux_sym_8744 (Nat.zero_le 5) R)) aux_sym_1090
  refine ⟨(aux_sym_4565 l').map (aux_sym_5088 h_step_565⁻¹).mulVecLin, ⟨ad.1, u1.1, u1.2.1, u4⟩, Set.ext fun z => ⟨fun h => ⟨h.1, aux_subset_lem_45 ul h.2⟩, fun h => ⟨h.1,
    aux_sym_8753.le ⟨_, f2 _ (w'.le ⟨z, h, rfl⟩), fx z (aux_mem_lem_1638 h.1.1 h.2.1)⟩⟩⟩,
    ⟨k, aux_sym_5336.trans (aux_le_lem_8743 aux_sym_8744 (n := 99) (by decide) R), aux_sym_122.aux_lem_17073 h_step_54024 aux_sym_5555⟩, fun γ i η o z aux_sym_7081 aux_sym_7014 aux_sym_619 => ?_⟩
  obtain ⟨𝔩, c₁⟩ := aux_sym_2832.aux_exists_lem_379 a.G γ l.1
  obtain ⟨p1, -, p2, -⟩ := (aux_sym_2832.aux_lem_4573 a.G a.l i c₁).2.2 x.1 m.1
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_sym_122.aux_sym_79 y.lv y.aux_sym_6849 (((y.lv B.E 3).1 η).1 o).1 u1
  rw [p2] at aux_sym_7014 ⊢
  rw [aux_sym_1492] at aux_sym_619 ⊢
  obtain ⟨r1, r2, -⟩ := (a.l.fld_256 g r _ _ (p1 n.1)).2.1 _ aux_sym_7014
  obtain ⟨aux_sym_1252, aux_sym_8663⟩ := (y.aux_sym_5791 _ _ _ aux_sym_1323).1 _ aux_sym_619
  refine ⟨(𝔩, _), ⟨r1, aux_sym_1252⟩, ?_, Set.ext fun w => ?_⟩
  · rw [aux_eq_lem_13396 a (l := (𝔩, _)) r1.2.1, ← md', aux_eq_lem_13396 a n'.1.2.1]
    exact add_le_add ((aux_eq_lem_8529 a (p1 n.1) aux_sym_7014).trans ((aux_eq_lem_2036 a tr i m n.1 c₁).trans (aux_eq_lem_2036 a tr i₀ m n.1 c).symm)).le
      ((aux_le_lem_2017 inf_le_left).trans (aux_sym_8663.trans (aux_sym_4257.trans aux_sym_10939)).le)
  · have aux_sym_1726 := aux_sym_122.aux_eq_lem_15017 (D := B.E) aux_sym_619.2
    exact ⟨fun h => ⟨aux_mem_lem_1638 h.1.1 h.2.1, r2.le h.1, aux_sym_1726.le h.2⟩, fun h => ⟨r2.ge h.2.1, aux_sym_1726.ge h.2.2⟩⟩
end AuxNs5875.H.AuxNs1125
