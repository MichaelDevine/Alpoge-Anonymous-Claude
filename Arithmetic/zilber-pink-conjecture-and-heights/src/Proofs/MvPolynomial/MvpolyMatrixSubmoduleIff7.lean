import Proofs.MvPolynomial.MvpolyMatrixFinrank36
import Proofs.MvPolynomial.MvpolyMatrixFinrankIff4
import Proofs.MvPolynomial.MvpolyPolyMatrixEq89

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.G
open aux_sym_6671 aux_sym_6671.L AuxNs1671.L AuxNs6218 MvPolynomial Matrix
open aux_sym_9078.F (aux_sym_138 aux_sym_223 mvpolyComplexCoeffDef_14)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : AuxNs6218 g} {l : B.L r}

theorem aux_iff_lem_1862 (a : AuxStruct182) {𝔩 : aux_sym_9078.Lie (g + r)} (p : ∀ A ∈ 𝔩, aux_sym_2832.auxDef_2505 A) : ∃ 𝔮 : aux_sym_9078.Lie (g + r), (∀ A ∈ 𝔮, aux_sym_2832.auxDef_2505 A) ∧ 𝔩 ≤ 𝔮 ∧
    𝔮 ≤ 𝔩.normalizer ∧ ∀ T, aux_sym_2832.aux_sym_5787 𝔩 T ↔ aux_sym_2832.aux_sym_7570 𝔮 T := by
  obtain ⟨𝔭, p1, p2⟩ := (a.l.fld_1691 g r).2.1
  exact ⟨𝔭 ⊓ 𝔩.normalizer, fun A h => (p1 A).1 h.1, le_inf (fun A h => (p1 A).2 (p A h)) 𝔩.le_normalizer, inf_le_right, fun T =>
    ⟨fun h => (p2 T h.1).1.aux_lem_23197 a.l h, fun h => (((a.l.fld_1691 g r).2.2 T h.1).2.2.2.1 _ p).2 ((h.aux_le_lem_7911 a.l).trans inf_le_right)⟩⟩
theorem aux_sym_3328 (a : AuxStruct182) (aux_sym_3798 : auxDef_4049) {x x₁ : B.P r} (n : aux_sym_5787 l x) (n₁ : aux_sym_5787 l x₁) : aux_sym_5355 l x = aux_sym_5355 l x₁ := by
  obtain ⟨𝔮, -, aux_sym_1323, aux_sym_1492, aux_sym_6480⟩ := aux_iff_lem_1862 a n.1.2.1
  obtain ⟨h_step_15204, aux_sym_2540, -, s, -⟩ := a.l.aux_sym_9614 g r _ l.1 ⊥ _ ((aux_sym_6480 _).1 n₁.1) aux_sym_1323 aux_sym_1492 (aux_le_lem_1857 a _)
  obtain ⟨T, aux_sym_3055, aux_sym_2416, -⟩ := s.ex _ ((aux_sym_6480 _).1 n.1)
  obtain ⟨T', aux_sym_9490, aux_sym_4648, -⟩ := s.ex _ ((aux_sym_6480 _).1 n₁.1)
  have e2 := (a.l.fld_1646 g r _ _ _ ⊥ _ _ _ s (aux_le_lem_1857 a _) ((aux_sym_6480 _).1 n.1) aux_sym_3055 aux_sym_2416).2.1
  have aux_sym_755 := (a.l.fld_1646 g r _ _ _ ⊥ _ _ _ s (aux_le_lem_1857 a _) ((aux_sym_6480 _).1 n₁.1) aux_sym_9490 aux_sym_4648).2.1
  have aux_sym_6595 := ((aux_sym_6480 _).1 n.1).aux_eq_lem_13396 a.l ((aux_sym_6480 _).1 n₁.1)
  have aux_sym_8197 := aux_sym_2416.aux_eq_lem_13396 a.l aux_sym_4648
  obtain ⟨c1, c2, -⟩ := aux_eq_lem_559 (B := B) a aux_sym_3798 n.1
  obtain ⟨d1, d2, -⟩ := aux_eq_lem_559 (B := B) a aux_sym_3798 n₁.1
  have aux_sym_10146 := aux_le_lem_1167 c1 d1.1
  have aux_sym_10046 := aux_le_lem_1167 d1 c1.1
  have aux_sym_4544 := aux_le_lem_1167 (aux_eq_lem_16618 a aux_sym_3798 n).1 n₁.2.1
  have aux_sym_6327 := aux_le_lem_1167 (aux_eq_lem_16618 a aux_sym_3798 n₁).1 n.2.1
  rw [L.aux_eq_lem_13396 a n.1.2.1, L.aux_eq_lem_13396 a n.1.2.1]; omega
theorem aux_iff_lem_287 {E E₂ : AuxStruct54} {f f' : Fin E.n → Fin E₂.n} (i : L.aux_sym_6119 E₂ E f) (i' : L.aux_sym_6119 E₂ E f') {U : aux_sym_5898 E.n} (s : E.Sub U) :
    ∃ G, E₂.Sub G ∧ ∀ z, z ∈ aux_sym_4713 G ↔ (∀ x ∈ U, ad E.L ℝ (z ∘ f) *ᵥ aux_sym_8218 x ∈ aux_sym_4713 U) ∧ z ∘ f' - z ∘ f ∈ aux_sym_4713 U := by
  refine ⟨aux_sym_6869 f (aux_sym_2804 E U U) ⊓ U.comap (LinearMap.funLeft ℚ ℚ f' - LinearMap.funLeft ℚ ℚ f),
    fun a u b v => ⟨i.aux_sym_60 (aux_lem_20483 le_rfl) a u.1 b v.1, ?_⟩, fun z => ?_⟩
  · have u1 : a ∘ f' - a ∘ f ∈ U := u.2
    have v1 : b ∘ f' - b ∘ f ∈ U := v.2
    show (ad E₂.L ℚ a *ᵥ b) ∘ f' - (ad E₂.L ℚ a *ᵥ b) ∘ f ∈ U
    rw [i, i']
    convert add_mem (s _ u1 _ v1) (sub_mem (u.1 _ v1) (v.1 _ u1)) using 1
    show _ = _ + (ad E.L ℚ (a ∘ f) *ᵥ _ - ad E.L ℚ (b ∘ f) *ᵥ _)
    rw [aux_eq_lem_10312 (b ∘ f)]
    simp only [aux_sym_6328, sub_mulVec, mulVec_sub]; abel
  · rw [aux_eq_lem_7561, Submodule.mem_inf, aux_iff_lem_2020, aux_iff_lem_868]
    simp only [aux_lem_33201]
    refine and_congr_right fun _ => forall_congr' fun φ => Iff.of_eq (congrArg (· ∈ U) (funext fun k => ?_))
    simp [LinearMap.funLeft_apply]

theorem aux_sym_2024 (a : AuxStruct182) (y₀ : AuxStruct119) (rel : subfieldComplexDef_15) : complexDef_191 fun g r M _ _ B κ _ θ => ∀ c₀ (l : B.L r),
    ∃ 𝓡 : Finset (MvPolynomial ((aux_sym_2832.aux_sym_3063 g r M × κ) ⊕ aux_sym_2832.aux_sym_3063 g r M × κ) ℂ), ∀ p ∈ B.X r, ∀ q ∈ B.X r, aux_sym_2838 (aux_sym_2832.co M) θ p c₀ ≠ 0 →
      aux_sym_2838 (aux_sym_2832.co M) θ q c₀ ≠ 0 → ((∀ f ∈ 𝓡, eval (Sum.elim (aux_sym_138 (aux_sym_2838 (aux_sym_2832.co M) θ) c₀ p) (aux_sym_138 (aux_sym_2838 (aux_sym_2832.co M) θ) c₀ q)) f = 0) ↔
        ∃ y, aux_sym_5787 l y ∧ p ∈ aux_sym_1032 M {y} ∧ q ∈ aux_sym_1032 M (aux_sym_179 l y)) := fun g =>
  aux_sym_2832.AuxNs1460.mono (aux_sym_2832.AuxNs1460.aux_decl_400 (rel g) (a.b.fld_2600 g)) fun M _ ⟨rel, mu⟩ r _ _ h3 B κ _ θ 𝒯 b c₀ l => by
  by_cases ex : ∃ y, aux_sym_5787 l y
  swap
  · exact ⟨{1}, fun p _ q _ _ _ => ⟨fun h => (one_ne_zero ((map_one _).symm.trans (h 1 (Finset.mem_singleton_self _)))).elim,
      fun ⟨y, h, _⟩ => (ex ⟨y, h⟩).elim⟩⟩
  obtain ⟨x₁, n₁⟩ := ex
  obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
  obtain ⟨𝔮, q0, aux_sym_1323, aux_sym_1492, aux_sym_6480⟩ := aux_iff_lem_1862 a n₁.1.2.1
  obtain ⟨𝔥, h_step_39911⟩ := (a.l.fld_172 g r g r).2.2.2 _ l.1 𝔮 q0 aux_sym_1323 aux_sym_1492 le_rfl
  obtain ⟨E₂, e₂, h₂⟩ := y₀.pd B.E B.E
  obtain ⟨G, g1, g2⟩ := aux_iff_lem_287 (aux_sym_6636 h₂) (aux_lem_3101 h₂) n₁.2.2.1
  obtain ⟨T, t1, t2⟩ := rel h3 r _ _ 𝒟 𝒟 B B E₂ e₂ 𝔥 G _ _ _ _ _ _ ⊤ h₂ b b le_top (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    fun Y hY => by
      obtain ⟨T, T', e, a1, a2, a3⟩ := (h_step_39911 Y).1 hY
      refine ⟨T, T', e, fun Z z Z' z' => (h_step_39911 _).2 ⟨Z, Z', rfl, a1.aux_lem_26489.1 (aux_sym_2832.aux_subset_lem_45 (aux_le_lem_1857 a _) _ z),
        a2.aux_lem_26489.1 (aux_sym_2832.aux_subset_lem_45 (aux_le_lem_1857 a _) _ z'), z'.1, ?_⟩⟩
      simpa using sub_mem (add_mem (aux_sym_2832.aux_lem_27600 (aux_le_lem_1857 a _) z'.2) a3.2) (aux_sym_2832.aux_lem_27600 (aux_le_lem_1857 a _) z.2)
  have aux_sym_8248 : ∀ z z', AuxNs21 B B e₂ 𝔥 G z z' ↔ aux_sym_5787 l z ∧ z' ∈ aux_sym_179 l z := fun z z' => by
    have aux_sym_4257 := g2 (aux_sym_2902.aux_sym_297 e₂ (B.aux_decl_311 z) (B.aux_decl_311 z'))
    rw [aux_sym_6641, aux_sym_4129] at aux_sym_4257
    refine ⟨fun ⟨c1, c2, _, aux_sym_10146⟩ => ?_, fun w => ⟨(h_step_39911 _).2 ⟨_, _, rfl, (aux_sym_6480 _).1 w.1.1,
      ((aux_sym_6480 _).1 w.1.1).aux_lem_26489.1 (aux_sym_2832.aux_subset_lem_45 aux_sym_1323 _ w.2.1), w.2.1⟩, (h₂.2.1 _ _).2 ⟨w.1.2.1, w.2.2.1⟩, g1, aux_sym_4257.2 ⟨w.1.2.2.2, w.2.2.2⟩⟩⟩
    obtain ⟨T, T', e, a1, -, a3⟩ := (h_step_39911 _).1 c1
    obtain ⟨rfl, rfl⟩ := aux_eq_lem_14366 e
    obtain ⟨m1, aux_sym_1112⟩ := (h₂.2.1 _ _).1 c2
    exact ⟨⟨(aux_sym_6480 _).2 a1, m1, n₁.2.2.1, (aux_sym_4257.1 aux_sym_10146).1⟩, a3, aux_sym_1112, (aux_sym_4257.1 aux_sym_10146).2⟩
  obtain ⟨d, hd⟩ : ∃ d, ∀ i, (𝒟.α i).degree = d := (isEmpty_or_nonempty _).elim (fun h => ⟨0, h.elim⟩) fun ⟨i⟩ => ⟨_, fun k => (𝒟.hom k i).1⟩
  let aux_sym_874 := fun i : Fin 𝒟.n × κ => rename (·, c₀.2) (monomial (𝒟.α i.1) (1 : ℂ)) * .X (c₀.1, i.2)
  have aux_sym_3994 : ∀ p, aux_sym_2838 (aux_sym_2832.co M) θ p c₀ ≠ 0 → ∃ s, s ≠ 0 ∧ ∀ i, eval (aux_sym_138 (aux_sym_2838 (aux_sym_2832.co M) θ) c₀ p) (aux_sym_874 i) = s * aux_sym_2838 𝒟.θ θ p i := fun p n =>
    have n := mul_ne_zero_iff.1 n
    ⟨_, mul_ne_zero (pow_ne_zero d (inv_ne_zero n.1)) (inv_ne_zero n.2), fun i => by
      rw [map_mul, eval_rename, eval_X, show aux_sym_138 (aux_sym_2838 (aux_sym_2832.co M) θ) c₀ p ∘ (·, c₀.2) = (aux_sym_2832.co M p.1 c₀.1)⁻¹ • aux_sym_2832.co M p.1 from
        funext fun k => (mul_div_mul_right _ _ n.2).trans (div_eq_inv_mul _ _), aux_sym_6671.G.hom (isHomogeneous_monomial _ (hd _)), eval_monomial,
        one_mul, show aux_sym_138 (aux_sym_2838 (aux_sym_2832.co M) θ) c₀ p (c₀.1, i.2) = _ from (mul_div_mul_left _ _ n.1).trans (div_eq_inv_mul _ _),
        mul_mul_mul_comm]
      rfl⟩
  choose! k P hP using t1
  obtain ⟨𝓡, h_step_17162⟩ := aux_sym_6671.G.aux_lem_16031 ((fun F => bind₁ (fun i => rename Sum.inl (aux_sym_874 i.1) * rename Sum.inr (aux_sym_874 i.2)) (@P F)) '' T)
  refine ⟨𝓡, fun p hp q hq p0 q0 => (h_step_17162 _).trans (Iff.trans ?_ ((Set.ext_iff.1 t2 (p, q)).symm.trans ?_))⟩
  · obtain ⟨s, s0, e⟩ := aux_sym_3994 p p0
    obtain ⟨s', s1, e'⟩ := aux_sym_3994 q q0
    refine Set.forall_mem_image.trans ((forall₂_congr fun F u => ?_).trans (and_iff_right ⟨hp, hq⟩).symm)
    simp only [aux_sym_2832.eval_eq_lem_132, map_mul, aux_sym_6671.G.aux_sym_1783, aux_sym_6671.G.of_complex_lem_270, e, e', mul_mul_mul_comm s]
    rw [congrFun (hP u).2.2 (p, q)]
    exact (iff_of_eq (congrArg (· = 0) (aux_sym_6671.G.hom (hP u).1 (s * s') _))).trans (mul_eq_zero.trans
      (or_iff_right (pow_ne_zero _ (mul_ne_zero s0 s1))))
  · simp only [Set.mem_setOf_eq, aux_sym_8248]
    refine ⟨fun ⟨_, z, c1, z', c2, aux_sym_10146, aux_sym_10046⟩ => ?_, fun ⟨y, c1, c2, aux_sym_10146⟩ => ?_⟩
    · obtain ⟨_, rfl, d1, -⟩ := aux_mem_lem_1600 a (Set.singleton_subset_iff.2 hp) c1
      obtain ⟨_, rfl, d2, -⟩ := aux_mem_lem_1600 a (Set.singleton_subset_iff.2 hq) c2
      exact ⟨z, aux_sym_10146, d1, aux_subset_lem_64 (Set.singleton_subset_iff.2 aux_sym_10046) d2⟩
    · obtain ⟨_, rfl, d1, -⟩ := aux_mem_lem_1600 a (Set.singleton_subset_iff.2 (aux_mem_lem_1638 c1.1.1 c1.2.1)) c2
      obtain ⟨z', d2, d3, -⟩ := aux_mem_lem_1600 a (fun z u => aux_mem_lem_1638 u.1.1 u.2.1) aux_sym_10146
      exact ⟨⟨hp, hq⟩, _, d1, z', d3, c1, d2⟩
end AuxNs1671.G
