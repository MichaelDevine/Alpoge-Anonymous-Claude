import Proofs.MvPolynomial.MvpolyMatrixZmodIff
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLe3

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.aux_sym_235
open aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218 AuxNs1671.T AuxNs1671.J MvPolynomial Filter Topology Metric Matrix
open aux_sym_9078 (aux_sym_5591 aux_sym_8435)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_2832 (AuxNs3229 co aux_decl_215 aux_sym_6554)
open aux_sym_2832.N (aux_lem_7253 aux_eq_lem_481 aux_lem_14402 aux_sym_4359)
open aux_sym_2832.C (aux_lem_29024)
open aux_sym_2832.aux_sym_3964 (box auxDef_5228)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M b c e N : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} {κ : Type} [Fintype κ] {θ : aux_sym_3583 B.D.n ℝ → κ → ℂ}

def aux_sym_10910 (b : ℕ) (p : B.P r) : Prop := AuxNs893.auxDef_5027 p.1 ∧ aux_sym_4729.aux_sym_6687 B.D b p.2
def aux_sym_3558 (l : B.L r) : Set (B.P r) := {z | aux_sym_7570 l z}
theorem aux_subset_lem_155 {l : B.L r} : aux_sym_3558 l ⊆ B.X r := fun _ h => AuxNs1671.L.aux_mem_lem_1638 h.1.1 h.2.1

theorem aux_sym_3763 {D : AuxStruct54} {U : aux_sym_5898 D.n} {y v} (o : D.aux_sym_5787 U y) (h : D.AuxNs244 U N v) :
    LinearMap.range (v.map (Int.cast : ℤ → ℚ)).mulVecLin = U := by
  have m : ∀ a, v.map (Int.cast : ℤ → ℚ) *ᵥ a ∈ U := aux_sym_122.aux_mem_lem_735 (W := U.comap (v.map (Int.cast : ℤ → ℚ)).mulVecLin)
    fun a => by rw [Submodule.mem_comap, mulVecLin_apply, ← aux_sym_122.aux_eq_lem_11509]; exact (h.2 a).1
  refine le_antisymm (by rintro _ ⟨a, rfl⟩; exact m a) fun a ha => ⟨(N : ℚ)⁻¹ • a, ?_⟩
  have z := aux_sym_122.aux_sym_5360 o (sub_mem (U.smul_mem (N : ℚ) ha) (m a)) fun w hw => by
    have := aux_sym_122.aux_mem_lem_735 (W := LinearMap.ker ((Matrix.toLinearMap₂' ℚ (aux_sym_9261 D.L ℚ)).flip w ∘ₗ
      ((N : ℚ) • LinearMap.id - (v.map (Int.cast : ℤ → ℚ)).mulVecLin))) (fun a => by
        have := (h.2 a).2 w hw
        rw [aux_sym_122.aux_eq_lem_11509] at this
        exact (Matrix.toLinearMap₂'_apply' _ _ _).trans this) a
    exact (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans this
  rw [map_smul, mulVecLin_apply, ← sub_eq_zero.1 z, inv_smul_smul₀ (Nat.cast_ne_zero.2 h.1.ne')]

theorem aux_sym_3750 (x : AuxStruct44) (ms : auxDef_5228 g r e) {b' : ℕ} (aux_sym_3555 : ∀ y : B.P r, aux_sym_10910 b y → aux_sym_4729.aux_sym_6687 B.E b' (B.aux_decl_311 y)) (aux_sym_2767 : aux_sym_4729.AuxNs3778 B.E b' c) (N : ℕ) :
    ∃ 𝒩 : Finset (Set (B.P r)), 𝒩.card ≤ (N + 2) ^ ((2 + e) * ((g + r + (g + r)) * (g + r + (g + r)) * ((g + r + (g + r)) * (g + r + (g + r)))) +
      (2 * c + 2) * (B.E.n * B.E.n)) ∧ ∀ l y, aux_sym_10910 b y → aux_sym_7570 l y → aux_sym_1601 l N → aux_sym_3558 l ∈ 𝒩 := by
  classical
  refine ⟨(box (g + r) ((N + 2) ^ e) ×ˢ Fintype.piFinset fun _ : Fin B.E.n × Fin B.E.n => Finset.Icc (-((c * N ^ 2 : ℕ) : ℤ)) (c * N ^ 2 : ℕ)).image
    fun t => {z | z.1 ∈ aux_sym_2832.aux_sym_3964.aux_sym_94 t.1 ∧ B.E.aux_sym_7570 (LinearMap.range ((of fun i j => t.2 (i, j)).map (Int.cast : ℤ → ℚ)).mulVecLin) (B.aux_decl_311 z)},
    Finset.card_image_le.trans ?_, fun l y q ad ⟨s, N', s1, s2⟩ => ?_⟩
  · rw [Finset.card_product, pow_add, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, pow_mul _ (2 * c + 2),
      Fintype.card_prod, Fintype.card_fin]
    refine Nat.mul_le_mul (AuxNs893.S.aux_sym_2596 _ _ _) (Nat.pow_le_pow_left ?_ _)
    have := AuxNs893.S.aux_sym_9569 (2 * c) N 2
    have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (N.le_add_right 2) 2)
    rw [mul_assoc] at *
    omega
  obtain ⟨h, h1, h2⟩ := ms _ _ N q.1 ad.1 s
  have n := L.aux_lem_4423 ad.2
  obtain ⟨v, p⟩ := ((x.aux_sym_10256 _ _ _ n).2.1 N').1 s2
  have dt : aux_sym_2832.N.aux_sym_10990 (fun x => (h x.1 x.2.1 x.2.2 : ℂ)) = aux_sym_2832.aux_sym_13 l.1 := (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans h2.symm
  refine Finset.mem_image.2 ⟨(fun x => h x.1 x.2.1 x.2.2, fun x => v x.1 x.2), Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun x =>
    Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast h1 x.1 x.2.1 x.2.2)), Fintype.mem_piFinset.2 fun x => Finset.mem_Icc.2 (abs_le.1
      ((aux_sym_2767 _ _ _ _ (aux_sym_3555 y q) n p _ _).trans (by exact_mod_cast Nat.mul_le_mul_left c (Nat.pow_le_pow_left s1 2))))⟩,
    Set.ext fun z => and_congr ?_ (iff_of_eq (congrArg (B.E.aux_sym_7570 · (B.aux_decl_311 z)) (aux_sym_3763 n p)))⟩
  rw [aux_sym_2832.aux_sym_3964.aux_sym_94, dt]
  exact ⟨fun u => ⟨u.1, ad.1.2.1, u.2⟩, fun u => ⟨u.1, u.2.2⟩⟩

def AuxNs195 (Θ : B.P r → κ → ℂ) (b K : ℕ) : Prop := ∀ (l : B.L r) V (T : Finset (B.P r)), aux_sym_3620.AuxNs6792 (B.X r) Θ Set.univ b V →
  (∀ p ∈ T, AuxNs893.auxDef_5027 p.1 ∧ aux_sym_4729.aux_sym_6687 B.D b p.2 ∧ aux_sym_7570 l p ∧ p ∈ V) → K < T.card →
    ∃ x : ℂ → B.P r, AuxNs4853 x ∧ x 0 ∈ T ∧ ∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ aux_sym_7570 l (x t)
def aux_sym_304 (D : aux_sym_2832.AuxNs462 g r M 𝔲) (θ : aux_sym_3583 B.D.n ℝ → κ → ℂ) {w : ℕ} (c₀ : Fin D.n × κ) (j : Fin w → Fin D.n × κ) (s : Fin w → ℂ)
    (Z : aux_sym_2832.aux_sym_4509 g r M 𝔲) (z : B.P r) : Prop := z.1 ∈ Z.AuxStruct4 ∩ Z.Z ∧ aux_sym_2838 D.θ θ z c₀ ≠ 0 ∧ aux_sym_138 (aux_sym_2838 D.θ θ) c₀ z ∘ j = s

variable (a : AuxStruct182) (x₀ : AuxStruct44) {c₁ : ℝ} {𝒯} (hg : aux_sym_2832.aux_sym_8606 g M c₁ 𝒯) {h_step_53088} (hb : B.D.Base M θ h_step_53088)
include a hb
theorem aux_sym_4293 (x₀ : AuxStruct44) (aux_sym_2187 : complexEventuallyNhdsDef_6) {K : ℕ} (cn : AuxNs195 (aux_sym_2838 (co (r := r) M) θ) b K) {W : B.P r → Prop} (h : aux_sym_9593 (B.X r) (aux_sym_2838 (co M) θ) b W) (l : B.L r)
    (aux_sym_1771 : {z ∈ aux_sym_3558 l | W z}.Countable) (T : Finset (B.P r)) (hT : ∀ p ∈ T, aux_sym_10910 b p ∧ aux_sym_7570 l p ∧ W p) : T.card ≤ K := by
  obtain ⟨P, ι, _, U, h1, h2, h3⟩ := h
  refine not_lt.1 fun k => ?_
  have m := fun p o => (h3 p (aux_subset_lem_155 (hT p o).2.1)).1 (hT p o).2.2
  obtain ⟨x, x1, aux_sym_9368, aux_sym_9616⟩ := cn l _ T h1.aux_sym_23 (fun p o => ⟨(hT p o).1.1, (hT p o).1.2, (hT p o).2.1, aux_subset_lem_155 (hT p o).2.1, (m p o).1⟩) k
  obtain ⟨y, aux_sym_2778, -, y2, -⟩ := complex_dist_of_eventually_lem x₀ aux_sym_2187 x1 (P := fun z => z ∈ aux_sym_3558 l ∧ W z) (by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos, eventually_all.2 fun k => (h2 k).ev
      (fun i => (aux_sym_2832.N.of_complex_lem_331 a.b x1.1 M i.1).mul (of_complex_lem_657 x1 hb i.2)) (aux_mem_lem_668 x1) ((m _ aux_sym_9368).2 k)] with t t1 t2
    exact ⟨(aux_sym_9616 t t1).2, (h3 _ (aux_sym_9616 t t1).1.1).2 ⟨(aux_sym_9616 t t1).1.2, t2⟩⟩)
  obtain ⟨t, t1, t2⟩ := aux_sym_2778.2.2.2
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  exact t2 (aux_eq_lem_2597 x₀ (aux_mem_lem_668 aux_sym_2778 t t1) (aux_mem_lem_668 aux_sym_2778 0 z0) (funext fun i => (aux_sym_1771.image fun z => aux_decl_368 z i).isTotallyDisconnected _
    (Set.image_subset_iff.2 fun t w => ⟨_, y2 t w, rfl⟩) ((convex_ball _ _).isPreconnected.image _ (aux_lem_21523 aux_sym_2778 i).continuousOn)
    ⟨t, t1, rfl⟩ ⟨0, z0, rfl⟩))
include hg
theorem aux_lem_12755 {γ δ} (u : γ ∈ aux_sym_2832.aux_sym_5353 g r M) (v : δ ∈ B.D.aux_sym_5807 M) {z : B.P r} (m : z ∈ B.X r) (m' : aux_sym_192 γ δ z ∈ B.X r) :
    aux_sym_5591 (aux_sym_2838 (co M) θ z) (aux_sym_2838 (co M) θ (aux_sym_192 γ δ z)) :=
  of_complex_lem_365 ((((a.b.aux_sym_9596 g r M _ _ hg).mem _).1 u).2 _ m.1) ((hb.sep _ m.2 _ m'.2).2 ⟨δ, v, rfl⟩)
section
variable {D : aux_sym_2832.AuxNs462 g r M 𝔲} {w : ℕ} (c₀ : Fin D.n × κ) (j : Fin w → Fin D.n × κ) (s : Fin w → ℂ) {Z : aux_sym_2832.aux_sym_4509 g r M 𝔲}
  (d1 : ∀ i, (D.α i).degree < b) (d2 : ∀ i, (Z.β' i).degree < b)
include d1 d2
theorem aux_lem_22778 : aux_sym_9593 (B.X r) (aux_sym_2838 (co M) θ) b (aux_sym_304 D θ c₀ j s Z) := by
  have n : ∀ z ∈ B.X r, co M z.1 ≠ 0 ∧ θ z.2 ≠ 0 := fun z m => ⟨aux_sym_2832.C.aux_lem_29386 (a.b.aux_sym_9596 g r M _ _ hg) m.1, hb.model.ne _ m.2⟩
  refine ⟨fun z => ∀ o, Sum.elim (fun i z => aux_sym_2838 D.θ θ z (j i) = s i * aux_sym_2838 D.θ θ z c₀)
      (fun i (z : B.P r) => aux_sym_2832.aux_sym_176 Z.β (co M z.1) i = aux_sym_2832.aux_sym_176 Z.β' (co M z.1) i) o z, _, inferInstance,
    Sum.elim (fun (_ : Unit) z => aux_sym_2838 D.θ θ z c₀ = 0) (Sum.elim (fun i z => aux_sym_2832.aux_sym_176 Z.β (co M z.1) i = 0)
      fun i z => aux_sym_2832.aux_sym_176 Z.β' (co M z.1) i = 0), aux_sym_4529.all ?_, ?_, fun z m => ?_⟩
  · rintro (i | i)
    · refine (aux_decl_122 n (isHomogeneous_monomial 1 (D.hom (j i).1 c₀.1).1) ((isHomogeneous_monomial 1 rfl).C_mul (s i)) (d1 c₀.1)
        (j i).2 c₀.2).congr fun z _ => ?_
      rw [map_mul, eval_C, ← aux_eq_lem_481, ← aux_eq_lem_481, mul_assoc]; rfl
    · refine (eval_eq_lem_36 n (isHomogeneous_monomial 1 (Z.deg i)) (isHomogeneous_monomial 1 rfl) (d2 i)).congr fun z _ => ?_
      rw [← aux_eq_lem_481, ← aux_eq_lem_481]; rfl
  · rintro (i | i | i)
    · refine (aux_decl_122 n (isHomogeneous_monomial 1 rfl) (isHomogeneous_zero _ _ _) (d1 c₀.1) c₀.2 c₀.2).congr fun z _ => ?_
      rw [map_zero, zero_mul, ← aux_eq_lem_481]; rfl
    · refine (eval_eq_lem_36 n (isHomogeneous_monomial 1 (Z.deg i)) (isHomogeneous_zero _ _ _) (d2 i)).congr fun z _ => ?_
      rw [map_zero, ← aux_eq_lem_481]; rfl
    · refine (eval_eq_lem_36 n (isHomogeneous_monomial 1 rfl) (isHomogeneous_zero _ _ _) (d2 i)).congr fun z _ => ?_
      rw [map_zero, ← aux_eq_lem_481]; rfl
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨⟨a1, a2⟩, a3, aux_sym_6438⟩ => ⟨⟨fun i => (div_eq_iff a3).1 (congrFun aux_sym_6438 i), congrFun a2.2⟩, fun _ => a3, fun i => (a1.2 i).1,
    fun i => (a1.2 i).2⟩, fun ⟨⟨a1, a2⟩, a3, aux_sym_6438, aux_sym_6135⟩ => ⟨⟨⟨m.1, fun i => ⟨aux_sym_6438 i, aux_sym_6135 i⟩⟩, m.1, funext a2⟩, a3 (),
      funext fun i => (div_eq_iff (a3 ())).2 (a1 i)⟩⟩
theorem aux_lem_16471 {S : Set (B.P r)} (aux_sym_7779 : S ⊆ B.X r)
    (hc : (aux_sym_138 (aux_sym_2838 D.θ θ) c₀ '' {τ ∈ S | aux_sym_2838 D.θ θ τ c₀ ≠ 0 ∧ aux_sym_138 (aux_sym_2838 D.θ θ) c₀ τ ∘ j = s}).Countable) :
    {z ∈ S | aux_sym_304 D θ c₀ j s Z z}.Countable := by
  refine (hc.biUnion (t := fun x _ => {T ∈ B.X r | aux_sym_304 D θ c₀ j s Z T ∧ aux_sym_138 (aux_sym_2838 D.θ θ) c₀ T = x}) fun x _ => ?a).mono ?b
  case b => exact fun T h => Set.mem_iUnion₂.2 ⟨_, ⟨T, ⟨h.1, h.2.2⟩, rfl⟩, aux_sym_7779 h.1, h.2, rfl⟩
  rcases Set.eq_empty_or_nonempty {T ∈ B.X r | aux_sym_304 D θ c₀ j s Z T ∧ aux_sym_138 (aux_sym_2838 D.θ θ) c₀ T = x} with e | ⟨T₁, a0, a1, rfl⟩
  · rw [e]; exact Set.countable_empty
  have := aux_lem_1816 (B := B) (r := r)
  refine ((Set.countable_univ (α := aux_sym_9078.aux_sym_5458 (g + r) × aux_sym_5527 B.D.n)).image2 ((a.b.fld_1274 g r M _ _ hg 𝔲 D).2 Z T₁.1 a1.1.1).2.1
    fun γ T => aux_sym_192 γ.1 γ.2 (T, T₁.2)).mono fun T ⟨a3, a2, e⟩ => ?_
  obtain ⟨p1, p2⟩ := AuxNs1671.M.of_complex_lem_609 (u := D.θ T₁.1) (u' := D.θ T.1) (v := θ T₁.2) (v' := θ T.2) ⟨aux_sym_2838 D.θ θ T c₀ / aux_sym_2838 D.θ θ T₁ c₀,
    div_ne_zero a2.2.1 a1.2.1, funext fun k => ((div_eq_iff a2.2.1).1 (congrFun e k)).trans (by
      simp only [aux_sym_138, Pi.smul_apply, smul_eq_mul, aux_sym_2838, aux_sym_5862]; ring)⟩ (Function.ne_iff.2 ⟨c₀, a2.2.1⟩)
  obtain ⟨γ, aux_sym_8407, T', aux_sym_6691, aux_sym_5404⟩ := (D.sep _ a0.1 _ a3.1).1 p1
  obtain ⟨δ, aux_sym_9087, aux_sym_7089⟩ := (hb.sep _ a0.2 _ a3.2).1 p2
  obtain rfl : T = aux_sym_192 γ δ (T', T₁.2) := Prod.ext aux_sym_5404 aux_sym_7089
  exact ⟨(γ, δ), trivial, T', ⟨aux_sym_6691, (((aux_lem_22778 a hg hb c₀ j s d1 d2).aux_sym_187 (z := (T', T₁.2)) ⟨aux_sym_6691.1, a0.2⟩ a3
    (aux_lem_12755 a hg hb aux_sym_8407 aux_sym_9087 ⟨aux_sym_6691.1, a0.2⟩ a3)).2 a2).1.2⟩, rfl⟩
end

variable (aux_sym_8424 : auxDef_6380) (l1 : finrankDef_40) (h3 : 3 ∣ M) (red : ∀ z ∈ B.X r, ∃ γ, AuxNs3229 γ ∧ ∃ δ ∈ B.D.aux_sym_5807 3, aux_sym_10910 b (aux_sym_192 γ δ z))
  {G : Finset (aux_sym_9078.aux_sym_5458 (g + r) × aux_sym_5527 B.D.n)} (hG : ∀ γ, AuxNs3229 γ → ∀ δ ∈ B.D.aux_sym_5807 3, ∃ t ∈ G, AuxNs3229 t.1 ∧ t.2 ∈ B.D.aux_sym_5807 3 ∧
    t.1⁻¹ * γ ∈ aux_sym_2832.aux_sym_5353 g r M ∧ t.2⁻¹ * δ ∈ B.D.aux_sym_5807 M) {𝒩 : Finset (Set (B.P r))} (h_step_34408 : ∀ l y, aux_sym_10910 b y → aux_sym_7570 l y → aux_sym_1601 l N → aux_sym_3558 l ∈ 𝒩)
include x₀ aux_sym_8424 l1 red hG h_step_34408
theorem aux_sym_2804 {S : Set (B.P r)} (h : AuxStruct232 M S N) {q : B.P r} (hq : q ∈ S) : ∃ t ∈ G, ∃ l y, AuxNs3229 t.1 ∧ t.2 ∈ B.D.aux_sym_5807 3 ∧ aux_sym_3558 l ∈ 𝒩 ∧ aux_sym_10910 b y ∧
    aux_sym_7570 l y ∧ aux_sym_5591 (aux_sym_2838 (co M) θ q) (aux_sym_2838 (co M) θ (aux_sym_192 t.1⁻¹ t.2⁻¹ y)) ∧ S = AuxNs6218.aux_sym_1032 M (aux_sym_192 t.1⁻¹ t.2⁻¹ '' aux_sym_3558 l) := by
  have L := (l1 g r B).2
  have wd : ∀ l x, aux_sym_7570 l x → aux_sym_179 l x = aux_sym_3558 l := fun l x h => Set.ext ((L l x).1 h).2
  have mm : ∀ {γ δ}, γ ∈ aux_sym_2832.aux_sym_5353 g r M → δ ∈ B.D.aux_sym_5807 M → ∀ p ∈ B.X r, aux_sym_192 γ δ p ∈ B.X r := fun u v p h =>
    ⟨aux_sym_2832.aux_sym_9938 a.G a.l (aux_sym_2832.aux_sym_9218 a.l u) h.1, AuxStruct23.aux_sym_9938 x₀.lv v h.2⟩
  obtain ⟨l, x, a₀, z, rfl⟩ := h
  rw [wd l x a₀] at hq ⊢
  obtain ⟨ε, e1, ε', e2, x, ad, rfl⟩ := hq
  obtain ⟨γ, i, δ, d, aux_sym_816⟩ := red x (aux_subset_lem_155 ad)
  obtain ⟨_, -, -, -, t⟩ := (aux_sym_8424 g r B).1 γ i δ d
  obtain ⟨l', -, -, t1, t2⟩ := t l
  obtain ⟨-, aux_sym_9222, aux_sym_8421, -⟩ := t2 x ((L l x).1 ad).1
  rw [wd l x ad, wd l' _ (aux_sym_9222 ad)] at aux_sym_8421
  obtain ⟨t, u1, aux_sym_8753, aux_sym_10939, u4, h_step_45198⟩ := hG γ i δ d
  refine ⟨t, u1, l', aux_sym_192 γ δ x, aux_sym_8753, aux_sym_10939, h_step_34408 _ _ aux_sym_816 (aux_sym_9222 ad) (t1 N z), aux_sym_816, aux_sym_9222 ad, ?_, ?_⟩
  · rw [← aux_lem_29333 a i (aux_sym_2832.aux_lem_7420 a.l aux_sym_8753) _ _ (aux_subset_lem_155 ad)]
    exact aux_lem_29024 (aux_lem_7253 (aux_lem_12755 a hg hb e1 e2 (aux_subset_lem_155 ad) (mm e1 e2 _ (aux_subset_lem_155 ad)))) (aux_lem_12755 a hg hb u4 h_step_45198 (aux_subset_lem_155 ad) (mm u4 h_step_45198 _ (aux_subset_lem_155 ad)))
  · rw [← aux_sym_8421, Set.image_image, Set.image_congr fun y (h : y ∈ aux_sym_3558 l) => (aux_lem_29333 a i (aux_sym_2832.aux_lem_7420 a.l aux_sym_8753) _ _ (aux_subset_lem_155 h)).symm]
    refine Set.Subset.antisymm ((aux_subset_lem_64 fun y hy => ?_).trans (aux_lem_19605 a ?_)) ((aux_subset_lem_64 ?_).trans (aux_lem_19605 a aux_subset_lem_155))
    · exact ⟨_, inv_mem u4, _, inv_mem h_step_45198, _, ⟨y, hy, rfl⟩, (aux_lem_25809 a (aux_sym_2832.aux_sym_9218 a.l u4) _ (aux_subset_lem_155 hy)).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact mm u4 h_step_45198 _ (aux_subset_lem_155 hy)
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, u4, _, h_step_45198, y, hy, rfl⟩

theorem card_le_lem_161 : {S : Set (B.P r) | aux_sym_1043 M 𝔲 S ∧ AuxStruct232 M S N}.ncard ≤ G.card * 𝒩.card := by
  classical
  rw [← Finset.card_product]
  refine le_trans (Set.ncard_le_ncard (fun S h => ?_) (Finset.finite_toSet _)) ((Set.ncard_coe_finset _).trans_le
    (Finset.card_image_le (f := fun x => AuxNs6218.aux_sym_1032 M (aux_sym_192 x.1.1⁻¹ x.1.2⁻¹ '' x.2))))
  obtain ⟨l, T, ad, -, e⟩ := id h.2
  obtain ⟨t, a1, l, -, -, -, a2, -, -, -, a3⟩ := aux_sym_2804 a x₀ hg hb aux_sym_8424 l1 red hG h_step_34408 h.2
    (e.ge (aux_mem_lem_2483 (((((l1 g r B).2 l T).1 ad).2 T).2 ad)))
  exact Finset.mem_image.2 ⟨(t, aux_sym_3558 l), Finset.mem_product.2 ⟨a1, a2⟩, a3.symm⟩

theorem card_le_of_complex_finset_lem_2 (aux_sym_2187 : complexEventuallyNhdsDef_6) {K w : ℕ} (cn : AuxNs195 (aux_sym_2838 (co (r := r) M) θ) b K) (D : aux_sym_2832.AuxNs462 g r M 𝔲) (d1 : ∀ i, (D.α i).degree < b) (d3 : 1 < b)
    {S : Set (B.P r)} (cl : aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_9078.F.aux_sym_4243 (aux_sym_2838 D.θ θ)) S) (h : AuxStruct232 M S N) (c₀ : Fin D.n × κ) (j : Fin w → Fin D.n × κ)
    (s : Fin w → ℂ) (hc : (aux_sym_138 (aux_sym_2838 D.θ θ) c₀ '' {τ ∈ S | aux_sym_2838 D.θ θ τ c₀ ≠ 0 ∧ aux_sym_138 (aux_sym_2838 D.θ θ) c₀ τ ∘ j = s}).Countable)
    (Q : Finset (B.P r)) (h1 : ∀ p ∈ Q, p ∈ S ∧ aux_sym_2838 D.θ θ p c₀ ≠ 0 ∧ aux_sym_138 (aux_sym_2838 D.θ θ) c₀ p ∘ j = s)
    (h2 : ∀ p ∈ Q, ∀ q ∈ Q, aux_sym_5591 (aux_sym_2838 D.θ θ p) (aux_sym_2838 D.θ θ q) → p = q) :
    Q.card ≤ K * (Fintype.card (aux_sym_6554 r → aux_sym_9078.aux_sym_6119 g M) * (G.card * 𝒩.card)) := by
  classical
  have aux_sym_9404 := a.b.aux_sym_9596 g r M _ _ hg
  choose Z aux_sym_7014 aux_sym_619 using aux_sym_2832.C.aux_ne_zero_lem_415 (g := g) (M := M) D.symm
  have d2 : ∀ o i, ((Z o).β' i).degree < b := fun o i => (aux_sym_7014 o i).trans_lt d3
  obtain ⟨n, hn⟩ := aux_sym_2832.C.aux_eq_lem_16590 D
  have key : ∀ p : Q, ∃ o, ∃ t ∈ G, ∃ l y, AuxNs3229 t.1 ∧ t.2 ∈ B.D.aux_sym_5807 3 ∧ aux_sym_3558 l ∈ 𝒩 ∧ aux_sym_10910 b y ∧ aux_sym_7570 l y ∧
      S = AuxNs6218.aux_sym_1032 M (aux_sym_192 t.1⁻¹ t.2⁻¹ '' aux_sym_3558 l) ∧ aux_sym_304 D θ c₀ j s (Z o) (aux_sym_192 t.1⁻¹ t.2⁻¹ y) ∧
        aux_sym_5591 (aux_sym_2838 D.θ θ p) (aux_sym_2838 D.θ θ (aux_sym_192 t.1⁻¹ t.2⁻¹ y)) := fun ⟨p, hp⟩ => by
    obtain ⟨a1, a2, a3⟩ := h1 p hp
    have m := aux_sym_4359 cl a1
    choose o ho using (aux_sym_9404.off p.1 m.1).2
    obtain ⟨aux_sym_5404, -, -, _, -, aux_sym_9087⟩ := (a.b.fld_1274 g r M _ _ hg 𝔲 D).2 _ p.1 (aux_sym_619 o p.1 m.1 ho)
    obtain ⟨-, -, -, aux_sym_6544⟩ := ((a.l.fld_1691 g r).2.2 p.1 m.1).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ : ∃ q ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) p.1, q ∈ (Z o).Z :=
      ⟨_, aux_sym_6544.ge ⟨_, (aux_sym_9087.self_of_nhdsWithin m.1).1, rfl⟩, (aux_sym_9087.self_of_nhdsWithin m.1).2⟩
    have aux_sym_9160 : aux_sym_5591 (aux_sym_2838 D.θ θ p) (aux_sym_2838 D.θ θ (q, p.2)) :=
      of_complex_lem_365 ((D.sep _ m.1 q aux_sym_1323.1).2 (aux_sym_2832.aux_mem_lem_2483 _ aux_sym_1323)) ⟨1, one_ne_zero, (one_smul _ _).symm⟩
    obtain ⟨t, ht, l, y, i, d, aux_sym_2778, y2, h_step_28263, aux_sym_9215, h_step_20990⟩ := aux_sym_2804 a x₀ hg hb aux_sym_8424 l1 red hG h_step_34408 h (aux_lem_14402 cl a1 (b := (q, p.2)) ⟨aux_sym_1323.1, m.2⟩ aux_sym_9160)
    have m' : aux_sym_192 t.1⁻¹ t.2⁻¹ y ∈ B.X r := aux_sym_4359 cl (h_step_20990.ge (aux_mem_lem_2483 ⟨y, h_step_28263, rfl⟩))
    obtain ⟨h_step_31393, h_step_34923⟩ := AuxNs1671.M.of_complex_lem_609 aux_sym_9215 (aux_sym_591 (aux_sym_2832.C.aux_lem_29386 aux_sym_9404 m'.1) (hb.model.ne _ m'.2))
    refine ⟨o, t, ht, l, y, i, d, aux_sym_2778, y2, h_step_28263, h_step_20990, ((aux_lem_22778 a hg hb c₀ j s d1 (d2 o)).aux_sym_187 (z := (q, p.2)) ⟨aux_sym_1323.1, m.2⟩ m' aux_sym_9215).1
      ⟨⟨aux_sym_5404 aux_sym_1323, aux_sym_1492⟩, ?_⟩, aux_lem_29024 aux_sym_9160 (of_complex_lem_365 (aux_sym_2832.C.aux_lem_7989 hn h_step_31393) h_step_34923)⟩
    obtain ⟨t, t0, e⟩ := aux_sym_9160
    refine ⟨by rw [e]; exact mul_ne_zero t0 a2, Eq.trans (funext fun k => ?_) a3⟩
    simp only [Function.comp, aux_sym_138, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ t0]
  choose o t aux_sym_5336 l y aux_sym_5555 aux_sym_3657 aux_sym_9236 aux_sym_4183 aux_sym_7150 aux_sym_9378 aux_sym_7587 aux_sym_1301 using key
  rw [← Fintype.card_coe Q, ← Finset.card_univ (α := Q), ← Finset.card_univ (α := aux_sym_6554 r → aux_sym_9078.aux_sym_6119 g M), ← Finset.card_product,
    ← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun p => (o p, t p, aux_sym_3558 (l p))) (fun p _ => Finset.mem_product.2
    ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨aux_sym_5336 p, aux_sym_9236 p⟩⟩) K fun x _ => not_lt.1 fun hC => ?_
  obtain ⟨p₁, U, hC, hU⟩ : ∃ (p₁ : Q) (U : Finset Q), K < U.card ∧ ∀ p ∈ U, o p = o p₁ ∧ t p = t p₁ ∧ aux_sym_3558 (l p) = aux_sym_3558 (l p₁) := by
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hC)
    exact ⟨p₁, _, hC, fun p hp => by
      simpa only [Prod.mk.injEq] using (Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp₁).2.symm⟩
  have i := aux_sym_2832.aux_lem_7420 a.l (aux_sym_5555 p₁)
  have aux_sym_1771 := (aux_lem_16471 a hg hb c₀ j s d1 (d2 (o p₁)) (aux_sym_4359 cl) hc).image (aux_sym_192 (B := B) (t p₁).1⁻¹⁻¹ (t p₁).2⁻¹⁻¹)
  replace aux_sym_1771 : {z ∈ aux_sym_3558 (l p₁) | aux_sym_304 D θ c₀ j s (Z (o p₁)) (aux_sym_192 (t p₁).1⁻¹ (t p₁).2⁻¹ z)}.Countable := by
    refine aux_sym_1771.mono fun z u => ?_
    exact ⟨_, ⟨(aux_sym_9378 p₁).ge (aux_mem_lem_2483 ⟨z, u.1, rfl⟩), u.2⟩, aux_lem_25809 a i _ (aux_subset_lem_155 u.1)⟩
  have := aux_sym_4293 a hb x₀ aux_sym_2187 cn ((aux_lem_22778 a hg hb c₀ j s d1 (d2 (o p₁))).pull (aux_decl_292 a x₀ hg.aux_sym_5190.1 (dvd_trans ⟨2, rfl⟩ hg.aux_sym_5190.2.1) hb i
    (inv_mem (aux_sym_3657 p₁)))) (l p₁) aux_sym_1771 (U.image y)
    (Finset.forall_mem_image.2 fun p hp => ⟨aux_sym_4183 p, (hU p hp).2.2.le (aux_sym_7150 p), by rw [← (hU p hp).1, ← (hU p hp).2.1]; exact aux_sym_7587 p⟩)
  rw [Finset.card_image_of_injOn fun p hp p' hp' e => Subtype.ext (h2 _ p.2 _ p'.2 (aux_lem_29024 (aux_sym_1301 p) (by
    rw [e, (hU p hp).2.1, ← (hU p' hp').2.1]; exact aux_lem_7253 (aux_sym_1301 p'))))] at this
  omega
end AuxNs5875.aux_sym_235
