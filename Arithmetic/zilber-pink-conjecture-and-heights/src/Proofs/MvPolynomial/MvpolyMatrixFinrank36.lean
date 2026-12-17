import Proofs.Finrank.FinrankComplexIUnionEq
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEq7
import Proofs.Matrix.MatrixFinrankSubmoduleEq8

set_option autoImplicit false
noncomputable section
namespace AuxNs1671
open aux_sym_6671 aux_sym_6671.L AuxNs1671.L AuxNs6218 aux_sym_9078.F AuxNs576 MvPolynomial Module Matrix
open aux_sym_9078 (aux_sym_5591)
open aux_sym_2832 (AuxNs1460.mono AuxNs1460.aux_decl_400)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def aux_sym_2804 (D : AuxStruct54) (U W : aux_sym_5898 D.n) : aux_sym_5898 D.n where
  carrier := {a | ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ W}
  add_mem' := fun a b x u => by rw [aux_sym_5935, add_mulVec]; exact add_mem (a x u) (b x u)
  zero_mem' := fun x _ => by rw [aux_eq_zero_lem_1359, zero_mulVec]; exact zero_mem _
  smul_mem' := fun c _ a x u => by rw [aux_sym_8511, smul_mulVec]; exact W.smul_mem c (a x u)
theorem aux_iff_lem_868 {D : AuxStruct54} {U W : aux_sym_5898 D.n} {y : aux_sym_3583 D.n ℝ} : y ∈ aux_sym_4713 (aux_sym_2804 D U W) ↔ ∀ x ∈ U, ad D.L ℝ y *ᵥ aux_sym_8218 x ∈ aux_sym_4713 W := by
  simp only [aux_lem_33201, aux_eq_lem_3564]
  exact ⟨fun h x u φ => h φ x u, fun h φ x u => h x u φ⟩
theorem aux_lem_20483 {D : AuxStruct54} {U W : aux_sym_5898 D.n} (h : W ≤ U) : D.Sub (aux_sym_2804 D U W) := fun a u b v x w => by
  rw [aux_eq_lem_5927, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact sub_mem (u _ (h (v x w))) (v _ (h (u x w)))
theorem aux_iff_lem_1942 {E E₂ : AuxStruct54} {f f' : Fin E.n → Fin E₂.n} (i : L.aux_sym_6119 E₂ E f) (i' : L.aux_sym_6119 E₂ E f') {U : aux_sym_5898 E.n} (s : E.Sub U) (t : aux_sym_3583 E.n ℤ) :
    ∃ G, E₂.Sub G ∧ ∀ z, z ∈ aux_sym_4713 G ↔ (∀ x ∈ U, ad E.L ℝ (z ∘ f) *ᵥ aux_sym_8218 x ∈ aux_sym_4713 U) ∧ z ∘ f' - z ∘ f ∈ aux_sym_4713 U ∧
      ∀ a ∈ U, ad E.L ℚ a *ᵥ aux_sym_7755 t = 0 → aux_sym_2902.aux_sym_8701 E (z ∘ f') a := by
  let C := U ⊓ aux_sym_2804 E (Submodule.span ℚ {aux_sym_7755 t}) ⊥
  have hC : ∀ a, a ∈ C ↔ a ∈ U ∧ ad E.L ℚ a *ᵥ aux_sym_7755 t = 0 := fun a => and_congr_right fun _ =>
    ⟨fun h => h _ (Submodule.mem_span_singleton_self _), fun h x u => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 u
      rw [mulVec_smul, h, smul_zero]; exact zero_mem _⟩
  refine ⟨aux_sym_6869 f (aux_sym_2804 E U U) ⊓ U.comap (LinearMap.funLeft ℚ ℚ f' - LinearMap.funLeft ℚ ℚ f) ⊓ aux_sym_6869 f' (aux_sym_2804 E C ⊥),
    fun a u b v => ⟨⟨i.aux_sym_60 (aux_lem_20483 le_rfl) a u.1.1 b v.1.1, ?_⟩, i'.aux_sym_60 (aux_lem_20483 bot_le) a u.2 b v.2⟩, fun z => ?_⟩
  · have u1 : a ∘ f' - a ∘ f ∈ U := u.1.2
    have v1 : b ∘ f' - b ∘ f ∈ U := v.1.2
    show (ad E₂.L ℚ a *ᵥ b) ∘ f' - (ad E₂.L ℚ a *ᵥ b) ∘ f ∈ U
    rw [i, i']
    convert add_mem (s _ u1 _ v1) (sub_mem (u.1.1 _ v1) (v.1.1 _ u1)) using 1
    show _ = _ + (ad E.L ℚ (a ∘ f) *ᵥ _ - ad E.L ℚ (b ∘ f) *ᵥ _)
    rw [aux_eq_lem_10312 (b ∘ f)]
    simp only [aux_sym_6328, sub_mulVec, mulVec_sub]; abel
  · rw [aux_eq_lem_7561, aux_eq_lem_7561, Submodule.mem_inf, Submodule.mem_inf, aux_iff_lem_2020, aux_iff_lem_2020, aux_iff_lem_868, aux_iff_lem_868, aux_lem_2528, and_assoc]
    refine and_congr_right fun _ => and_congr ?_ ⟨fun h a u v => h a ((hC a).2 ⟨u, v⟩), fun h a u => h a ((hC a).1 u).1 ((hC a).1 u).2⟩
    simp only [aux_lem_33201]
    refine forall_congr' fun φ => Iff.of_eq (congrArg (· ∈ U) (funext fun k => ?_))
    simp [LinearMap.funLeft_apply]
theorem aux_eq_lem_14366 {g r : ℕ} {a b c d : aux_sym_9078.aux_sym_3628 (g + r)} (h : aux_sym_2832.aux_sym_2836 a b = aux_sym_2832.aux_sym_2836 c d) : a = c ∧ b = d := by
  have := fromBlocks_inj.1 ((reindex _ _).injective h)
  exact ⟨this.1, this.2.2.2⟩
theorem aux_lem_29024 {κ : Type} {x y z : κ → ℂ} (h : aux_sym_5591 x y) (h' : aux_sym_5591 x z) (i j : κ) : y i / y j = z i / z j := by
  obtain ⟨s, a, rfl⟩ := h
  obtain ⟨s', a', rfl⟩ := h'
  simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ a, mul_div_mul_left _ _ a']
theorem of_complex_lem_160 {κ : Type} [Fintype κ] (x : κ → ℂ) : Countable (aux_sym_2832.aux_sym_4696 aux_sym_4014 x) := by
  rw [aux_sym_2832.aux_sym_4696, ← Subfield.closure_eq aux_sym_4014, ← Subfield.closure_union, ← Cardinal.mk_le_aleph0_iff]
  refine (Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.Countable.le_aleph0 (aux_sym_2832.complex_lem_71.union ?_)) le_rfl)
  exact (Set.countable_range fun p : κ × κ => x p.2 / x p.1).mono (by rintro _ ⟨a, b, e⟩; exact ⟨(a, b), e.symm⟩)

theorem aux_lem_32898 (a : AuxStruct182) (x₀ : AuxStruct44) (y₀ : AuxStruct119) (aux_sym_3798 : auxDef_4049) (aux_sym_8424 : auxDef_6380) (l1 : finrankDef_40) (aux_sym_6281 : finrankDef_73) (sg : complexDef_334) (aux_sym_1403 : auxDef_4306) (aux_sym_7193 : auxDef_11857) (rel : subfieldComplexDef_15)
    (aux_sym_6643 : iUnionDef_5) (al : auxDef_11638) : finrankDef_24 := by
  intro S g
  refine AuxNs1460.mono (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (al g) (aux_sym_6643 g)) (AuxNs1460.aux_decl_400 (aux_sym_1403 g) (AuxNs1460.aux_decl_400 (rel g) (a.b.fld_2600 g)))) ?_
  rintro M M0 ⟨⟨al, aux_sym_6643⟩, aux_sym_1403, rel, mu⟩ h3 f b l x₁ n₁ u
  have bs := fun D => ((S.C D).base M M0 h3).1
  have L := (l1 g b.r b.B).2
  obtain ⟨𝔭, p1, p2⟩ := (a.l.fld_1691 g b.r).2.1
  have aux_sym_6480 : ∀ T, aux_sym_2832.aux_sym_5787 l.1 T ↔ aux_sym_2832.aux_sym_7570 (𝔭 ⊓ l.1.normalizer) T := fun T => ⟨fun h => (p2 T h.1).1.aux_lem_23197 a.l h, fun h =>
    (((a.l.fld_1691 g b.r).2.2 T h.1).2.2.2.1 _ n₁.1.2.1).2 ((h.aux_le_lem_7911 a.l).trans inf_le_right)⟩
  obtain ⟨h_step_15204, aux_sym_2540, -, s, -⟩ := a.l.aux_sym_9614 g b.r _ l.1 b.𝔲 _ ((aux_sym_6480 _).1 n₁.1) (le_inf (fun A h => (p1 A).2 (n₁.1.2.1 A h)) l.1.le_normalizer) inf_le_right u
  have u₁ := le_inf_iff.1 s.le.2.2.2
  obtain ⟨aux_sym_993⟩ := mu b.r aux_sym_2540 (aux_sym_2832.aux_mem_lem_2757 a.l u₁.2 n₁.1.2.1)
  obtain ⟨t₀, ht⟩ := y₀.aux_sym_4985 b.B.E
  obtain ⟨N, hN⟩ := (x₀.aux_sym_10256 _ _ _ n₁.2).1
  obtain ⟨v, aux_sym_6589⟩ := ((x₀.aux_sym_10256 _ _ _ n₁.2).2.1 N).1 hN
  obtain ⟨E', e', h⟩ := y₀.pd b.B.aux_sym_9779 b.B.E
  obtain ⟨E₂, e₂, h₂⟩ := y₀.pd b.B.E E'
  have ex : ∀ x, aux_sym_5787 l x → ∃ x', aux_sym_9112 l h_step_15204 (v *ᵥ t₀) x x' := fun x n =>
    let ⟨T', a1, a2, _⟩ := s.ex _ ((aux_sym_6480 _).1 n.1)
    let ⟨y', aux_sym_8407, aux_sym_6691⟩ := y₀.t1 _ t₀ _ _ N v ht n.2 aux_sym_6589
    ⟨(T', y'), n, a1, a2, aux_sym_8407, aux_sym_6691⟩
  have aux_sym_9701 : ∀ x, aux_sym_5787 l x → aux_sym_5355 l x = aux_sym_5355 l x₁ := fun x n => by
    obtain ⟨x', w⟩ := ex x n
    obtain ⟨x'', w'⟩ := ex x₁ n₁
    have e2 := (a.l.fld_1646 g b.r _ _ _ b.𝔲 _ _ _ s u ((aux_sym_6480 _).1 n.1) w.2.1 w.2.2.1).2.1
    have aux_sym_755 := (a.l.fld_1646 g b.r _ _ _ b.𝔲 _ _ _ s u ((aux_sym_6480 _).1 n₁.1) w'.2.1 w'.2.2.1).2.1
    have aux_sym_6595 := ((aux_sym_6480 _).1 n.1).aux_eq_lem_13396 a.l ((aux_sym_6480 _).1 n₁.1)
    have aux_sym_8197 := w.2.2.1.aux_eq_lem_13396 a.l w'.2.2.1
    obtain ⟨c1, c2, -⟩ := aux_eq_lem_559 (B := b.B) a aux_sym_3798 n.1
    obtain ⟨d1, d2, -⟩ := aux_eq_lem_559 (B := b.B) a aux_sym_3798 n₁.1
    have aux_sym_10146 := aux_le_lem_1167 c1 d1.1
    have aux_sym_10046 := aux_le_lem_1167 d1 c1.1
    have aux_sym_4544 := aux_le_lem_1167 (aux_eq_lem_16618 a aux_sym_3798 n).1 n₁.2.1
    have aux_sym_6327 := aux_le_lem_1167 (aux_eq_lem_16618 a aux_sym_3798 n₁).1 n.2.1
    rw [AuxNs1671.L.aux_eq_lem_13396 a n.1.2.1, AuxNs1671.L.aux_eq_lem_13396 a n.1.2.1]; omega
  let b' : aux_sym_6119 g M := ⟨b.r, aux_sym_2540, aux_sym_993, b.B.up h⟩
  let R := fun (p : b.B.P b.r) (p' : (b.B.up h).P b.r) => p ∈ b.B.X b.r ∧ p' ∈ (b.B.up h).X b.r ∧
    ∃ x ∈ aux_sym_1032 M {p}, ∃ x' ∈ aux_sym_1032 (B := b.B.up h) M {p'}, aux_sym_9112 l h_step_15204 (v *ᵥ t₀) x x'
  have cl : aux_sym_223 (b.B.X b.r ×ˢ (b.B.up h).X b.r) (mvpolyComplexCoeffDef_14 (fun x (i : _ × _) => b.θ S x.1 i.1 * b'.θ S x.2 i.2) aux_sym_4014) {p | R p.1 p.2} := by
    obtain ⟨𝔥, h_step_39911⟩ := (a.l.fld_172 g b.r g b.r).2.2.2 (𝔭 ⊓ l.1.normalizer) l.1 h_step_15204 (fun A h => (p1 A).1 h.1) s.le.1 s.le.2.1 s.le.2.2.1
    obtain ⟨G, g1, g2⟩ := aux_iff_lem_1942 (f' := (e₂ ∘ .inr) ∘ (e' ∘ .inr)) (aux_sym_6636 h₂)
      (fun K _ c d => by rw [← Function.comp_assoc, aux_lem_3101 h₂, aux_lem_3101 h]; rfl) n₁.2.2.1 (v *ᵥ t₀)
    have := rel h3 b.r _ _ b.𝒟 aux_sym_993 b.B (b.B.up h) E₂ e₂ 𝔥 G _ _ _ _ _ _ aux_sym_4014 h₂ (bs _) (bs _) le_rfl (fun y => aux_sym_7193 _ _ M y M0 h3)
      (fun y => aux_sym_7193 _ _ M y M0 h3) fun Y hY => by
        obtain ⟨T, T', e, a1, a2, a3⟩ := (h_step_39911 Y).1 hY
        refine ⟨T, T', e, fun Z z Z' z' => (h_step_39911 _).2 ⟨Z, Z', rfl, a1.aux_lem_26489.1 (aux_sym_2832.aux_subset_lem_45 (u.trans s.le.1) _ z),
          a2.aux_lem_26489.1 (aux_sym_2832.aux_subset_lem_45 u₁.1 _ z'), z'.1, ?_⟩⟩
        simpa using sub_mem (add_mem (aux_sym_2832.aux_lem_27600 u₁.2 z'.2) a3.2) (aux_sym_2832.aux_lem_27600 u z.2)
    have aux_sym_8248 : ∀ z z', AuxNs21 b.B (b.B.up h) e₂ 𝔥 G z z' ↔ aux_sym_9112 l h_step_15204 (v *ᵥ t₀) z z' := fun z z' => by
      have aux_sym_1323 : aux_sym_2902.aux_sym_297 e₂ (b.B.aux_decl_311 z) ((b.B.up h).aux_decl_311 z') ∘ (e₂ ∘ .inl) = b.B.aux_decl_311 z := funext fun i => aux_eq_lem_9479 i
      have aux_sym_1492 : aux_sym_2902.aux_sym_297 e₂ (b.B.aux_decl_311 z) ((b.B.up h).aux_decl_311 z') ∘ ((e₂ ∘ .inr) ∘ (e' ∘ .inr)) = z'.2 := funext fun i => (aux_eq_lem_11551 _).trans (aux_eq_lem_11551 i)
      have aux_sym_4257 := g2 (aux_sym_2902.aux_sym_297 e₂ (b.B.aux_decl_311 z) ((b.B.up h).aux_decl_311 z'))
      rw [aux_sym_1323, aux_sym_1492] at aux_sym_4257
      refine ⟨fun ⟨c1, c2, _, aux_sym_10146⟩ => ?_, fun w => ⟨(h_step_39911 _).2 ⟨_, _, rfl, (aux_sym_6480 _).1 w.1.1, w.2.2.1, w.2.1⟩,
        (h₂.2.1 _ _).2 ⟨w.1.2.1, aux_lem_4089 (B := b.B.up h) ⟨w.2.1.1, w.2.2.2.1.1⟩⟩, g1, aux_sym_4257.2 ⟨w.1.2.2.2, w.2.2.2.1.2, w.2.2.2.2.2⟩⟩⟩
      obtain ⟨T, T', e, a1, a2, a3⟩ := (h_step_39911 _).1 c1
      obtain ⟨rfl, rfl⟩ := aux_eq_lem_14366 e
      obtain ⟨m1, aux_sym_1112⟩ := (h₂.2.1 _ _).1 c2
      obtain ⟨d1, d2, d3⟩ := aux_sym_4257.1 aux_sym_10146
      exact ⟨⟨(aux_sym_6480 _).2 a1, m1, n₁.2.2.1, d1⟩, a3, a2, ⟨((h.2.1 _ _).1 aux_sym_1112).2, d2⟩, (aux_sym_6589.2 t₀).1, d3⟩
    simp only [aux_sym_8248] at this
    convert this using 1
    exact Set.ext fun p => and_assoc.symm
  have h_step_55972 := ((sg _ _ _ _ _ _ _ _ _ _ (f b).model (f b').model).2 aux_sym_4014 _ fun p q => ⟨q.1, q.2.1⟩).1 cl
  have ad := fun (b : aux_sym_6119 g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have h_step_36735 : ∀ (b : aux_sym_6119 g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ aux_sym_1032 M {p}, x ∈ b.B.X b.r ∧ (f b).aux_sym_251.sd p + finrank ℚ b.𝔲 = aux_sym_5355 (aux_sym_2974 b.𝔲 x) x := by
    rintro b p hp _ ⟨γ, c, δ, d, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    obtain ⟨t1, -, t2⟩ := aux_eq_lem_825 aux_sym_8424 l1 b.𝒟.symm (aux_sym_2832.aux_sym_9218 a.l c) (aux_sym_10111 x₀.lv _ h3 d) hp
    exact ⟨t1, (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _) _ p (((l1 g b.r b.B).2 _ p).1 (ad b p hp)).1 le_sup_right).2.trans t2.symm⟩
  have aux_sym_3 : ∀ p ∈ b.B.X b.r, ∀ p' ∈ (b.B.up h).X b.r, ∀ x ∈ aux_sym_1032 M {p}, ∀ x' ∈ aux_sym_1032 (B := b.B.up h) M {p'}, aux_sym_9112 l h_step_15204 (v *ᵥ t₀) x x' →
      (f b').aux_sym_251.sd p' + aux_sym_5355 (l ⊓ aux_sym_2974 b.𝔲 x) x = (f b).aux_sym_251.sd p + finrank ℚ b.𝔲 := fun p hp p' hp' x c x' d w => by
    have aux_sym_2778 := (aux_sym_6281 g b.r b.B _ _ h l _ _ b.𝔲 _ _ x x' s u ((aux_sym_6480 _).1 w.1.1) w).1
    have y2 := (h_step_36735 b p hp x c).2
    have h_step_28263 : (f b').aux_sym_251.sd p' + finrank ℚ aux_sym_2540 = aux_sym_5355 (aux_sym_2974 aux_sym_2540 x') x' := (h_step_36735 b' p' hp' x' d).2
    omega
  have aux_sym_6587 : finrank ℚ b.𝔲 ≤ aux_sym_5355 l x₁ := by
    obtain ⟨-, c1, c2, -⟩ := (l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x₁ (((L l x₁).2 n₁).2.1 ((L l x₁).2 n₁).1)
    have := (((L l x₁).2 n₁).2.2.2 _ c1).2.2.1
    rwa [inf_eq_right.2 (show (aux_sym_2832.aux_decl_215 g b.𝔲, ⊥) ≤ l from ⟨u, bot_le⟩), c2] at this
  refine ⟨_, h_step_15204, aux_sym_2540, aux_sym_993, _, E', e', h, s, fun x n => ⟨(aux_sym_6480 _).1 n.1, aux_sym_9701 x n, ex x n⟩,
    ⟨R, aux_sym_5355 l x₁ - finrank ℚ b.𝔲, fun p p' r => ⟨r.1, r.2.1, ?_, ?_, ?_⟩, h_step_55972⟩, Nat.sub_add_cancel aux_sym_6587,
    fun p hp p' hp' => ⟨fun r => r.2.2, fun r => ⟨hp, hp', r⟩⟩⟩
  · intro c₀ c
    obtain ⟨t₁, -, t2, aux_sym_9222⟩ := aux_eq_lem_11557 (S := (f b).aux_sym_251) (S' := (f b').aux_sym_251) (R := R) h_step_55972
    have sep := (aux_sym_1403 b.r aux_sym_2540 aux_sym_993 h3 (b.B.up h) _ _ _ (bs _)).2
    choose! φ hφ using ex
    refine (a.G.f.fld_2850 _ (of_complex_lem_160 _)).2.1 _ ((Set.countable_range fun q : aux_sym_9078.aux_sym_5458 (g + b.r) × aux_sym_5527 b.B.D.n =>
      b'.θ S (φ (aux_sym_192 q.1 q.2 p)) c / b'.θ S (φ (aux_sym_192 q.1 q.2 p)) c₀).mono ?_)
    rintro _ ⟨σ, hσ, rfl⟩
    have hq : ∀ z ∈ aux_sym_4014, σ z = z := fun z q => hσ z (le_sup_left (a := aux_sym_4014) q)
    obtain ⟨p₁, c1, -⟩ := (f b').spec.aux_sym_7594 σ (hq _ (aux_sym_2832.iff_of_complex_lem_70.2 (f b').alg)) p' r.2.1
    obtain ⟨k, hk⟩ := Function.ne_iff.1 ((f b).model.ne p r.1)
    have aux_sym_5270 : σ (b.θ S p k) ≠ 0 := (map_ne_zero σ).2 hk
    obtain ⟨-, -, _, ⟨γ, -, δ, -, p₀, e, rfl⟩, x', d, w⟩ := aux_sym_9222 σ (fun z q => hq z (t2 q)) p p' p p₁ r ⟨r.1, r.1, b.θ S p k / σ (b.θ S p k),
      div_ne_zero hk aux_sym_5270, funext fun i => by
        have : σ (b.θ S p i / b.θ S p k) = b.θ S p i / b.θ S p k := hσ _ (le_sup_right (a := aux_sym_4014) (Subfield.subset_closure ⟨k, i, rfl⟩))
        rw [map_div₀, div_eq_div_iff aux_sym_5270 hk] at this
        show b.θ S p i = b.θ S p k / σ (b.θ S p k) * σ (b.θ S p i)
        rw [div_mul_eq_mul_div, eq_div_iff aux_sym_5270, ← this, mul_comm]⟩ c1
    rw [show p₀ = p from e] at w
    have w' := hφ _ w.1
    have aux_sym_3582 : x' ∈ (b.B.up h).X b.r := ⟨w.2.1.1, w.2.2.2.1.1⟩
    obtain ⟨p₂, e₂', o, -⟩ := aux_mem_lem_1600 a (Set.singleton_subset_iff.2 c1.2.1) d
    rw [show p₂ = p₁ from e₂'] at o
    have nu := ((l1 g b.r (b.B.up h)).1 aux_sym_2540 aux_sym_993.symm x' aux_sym_3582).2.1
    have aux_sym_7014 := (sep x' aux_sym_3582 p₁ c1.2.1).2 (aux_subset_lem_64 (Set.singleton_subset_iff.2 (((l1 g b.r _).2 _ _).2 nu).1) o)
    have h_step_51267 := (a.l.fld_1646 g b.r _ _ _ b.𝔲 _ _ _ s u ((aux_sym_6480 _).1 w.1.1) w.2.1 w.2.2.1).2.2.le ⟨w'.2.1, w.2.2.1.aux_lem_26489.2 w'.2.2.1⟩
    have e2 := (aux_sym_6281 g b.r b.B _ _ h l _ _ b.𝔲 _ _ _ x' s u ((aux_sym_6480 _).1 w.1.1) w).2.2 _ w'
    have e1 := (aux_eq_lem_559 (B := b.B.up h) a aux_sym_3798 nu.1).2.2 _ h_step_51267
    have aux_sym_619 := (sep x' aux_sym_3582 _ ⟨w'.2.1.1, w'.2.2.2.1.1⟩).2 (aux_mem_lem_2483 ⟨h_step_51267, by
      have aux_sym_3389 : aux_decl_220 (b.B.up h) (aux_sym_2832.aux_decl_215 g aux_sym_2540) ≤ ⊥ := fun c hc => b.B.aux_sym_10830.1 (((LieSubalgebra.mem_bot _).1
        (aux_le_lem_7343 a (aux_le_lem_9372 ((aux_le_lem_1375 a nu.1.2.1).1.trans aux_eq_lem_6371.le) hc))).trans (map_zero _).symm)
      have aux_sym_7858 := sub_eq_zero.1 (aux_lem_2528.le (aux_sym_2070.2 aux_sym_3389 e1.2))
      rw [show (b.B.up h).aux_decl_311 (φ _) = (b.B.up h).aux_decl_311 x' from congrArg₂ (aux_sym_2902.aux_sym_297 e') aux_sym_7858 e2]
      exact ⟨nu.2.1, by simp⟩⟩)
    refine ⟨(γ, δ), (aux_lem_29024 aux_sym_619 aux_sym_7014 c c₀).trans ?_⟩
    rw [map_div₀]
    exact aux_lem_29024 c1.2.2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩ c c₀
  · obtain ⟨hp, hp', x, c, x', d, w⟩ := r
    have aux_sym_2778 := aux_sym_3 p hp p' hp' x c x' d w
    have y2 := (((L l x).2 w.1).2.2.2 _ ((L _ x).1 (ad b x (h_step_36735 b p hp x c).1)).1).2.2.1
    have h_step_28263 := aux_sym_9701 x w.1
    exact (by omega : ∀ s s' k u m m', s' + k = s + u → k ≤ m → m = m' → u ≤ m' → s ≤ s' + (m' - u)) _ _ _ _ _ _ aux_sym_2778 y2 h_step_28263 aux_sym_6587
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 ((f b').model.ne p' r.2.1)
    have := of_complex_lem_160 (b'.θ S p')
    obtain ⟨K, K1, K2, aux_sym_5953⟩ : ∃ K : Subfield ℂ, IsAlgClosed K ∧ aux_sym_2832.aux_sym_4696 aux_sym_4014 (b'.θ S p') ≤ K ∧ ∀ t ∈ K, IsAlgebraic (aux_sym_2832.aux_sym_4696 aux_sym_4014 (b'.θ S p')) t :=
      ⟨(algebraicClosure (aux_sym_2832.aux_sym_4696 aux_sym_4014 (b'.θ S p')) ℂ).toSubfield, (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed,
        fun z q => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨z, q⟩ : aux_sym_2832.aux_sym_4696 aux_sym_4014 (b'.θ S p'))), fun _ q => mem_algebraicClosure_iff.1 q⟩
    have n0 := (f b).model.ne p r.1
    have s0 := aux_lem_22222 (S := (f b).aux_sym_251) (K := K) a.G r.1
    have h_step_27540 : aux_sym_4014 ≤ K := le_sup_left.trans K2
    have h_step_19319 : ∀ w ∈ (f b).aux_sym_251.aux_decl_322 K p, R w p' := fun w hw => by
      obtain ⟨𝓕, f1, f2⟩ := cl
      refine (Set.ext_iff.1 f2 (w, p')).2 ⟨⟨hw.1, r.2.1⟩, fun F hF => ?_⟩
      have z := ((Set.ext_iff.1 f2 (p, p')).1 r).2 F hF
      obtain ⟨j, P, aux_sym_1323, aux_sym_1492, rfl⟩ := f1 hF
      have ev : ∀ w, eval (b.θ S w) (bind₁ (fun i => MvPolynomial.X i.1 * C (aux_sym_138 (b'.θ S) k p' i.2)) P) =
          (b'.θ S p' k)⁻¹ ^ j * eval (fun i => b.θ S w i.1 * b'.θ S p' i.2) P := fun w => by
        rw [aux_sym_2832.eval_eq_lem_132, ← aux_sym_2832.aux_lem_5346 aux_sym_1323]
        congr 2; funext i; simp only [map_mul, eval_X, eval_C, aux_sym_138, Pi.smul_apply, smul_eq_mul]; ring
      have := hw.2 _ ⟨1 * j, _, aux_sym_1323.aeval _ fun i => (isHomogeneous_X ℂ i.1).mul (isHomogeneous_C _ _),
        aux_sym_2832.of_mvpoly_subfield_lem_8 (fun m => h_step_27540 (aux_sym_1492 m)) _ fun i => (aux_sym_2832.mvpoly_complex_of_subfield_lem_2 K _).mul (aux_sym_2832.mvpoly_complex_of_subfield_lem (K2 (le_sup_right (a := aux_sym_4014)
          (Subfield.subset_closure ⟨k, i.2, rfl⟩)))), rfl⟩ ((ev p).trans (mul_eq_zero_of_right _ z))
      exact (mul_eq_zero.1 ((ev w).symm.trans this)).resolve_left (pow_ne_zero _ (inv_ne_zero hk))
    have h_step_19273 := al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)
    have aux_sym_5928 := (aux_sym_6643 b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)).2
    have aux_sym_1626 : ∀ x z x', aux_sym_9112 l h_step_15204 (v *ᵥ t₀) x x' → aux_sym_9112 l h_step_15204 (v *ᵥ t₀) z x' → z ∈ aux_sym_179 l x := fun x z x' c d =>
      ⟨⟨d.1.1.1, by simpa using sub_mem c.2.1.2 d.2.1.2⟩, d.1.2.1, by simpa using sub_mem c.2.2.2.1.2 d.2.2.2.1.2⟩
    obtain ⟨_, ⟨x', d, x, w, rfl⟩, aux_sym_5944⟩ := aux_sym_5928 _ {Z | ∃ x' ∈ aux_sym_1032 (B := b.B.up h) M {p'}, ∃ x, aux_sym_9112 l h_step_15204 (v *ᵥ t₀) x x' ∧ Z = aux_sym_1032 M (aux_sym_179 l x)} s0
      ((Set.countable_range fun q : aux_sym_9078.aux_sym_5458 (g + b.r) × aux_sym_5527 b.B.E.n =>
        aux_sym_1032 M {x | aux_sym_9112 l h_step_15204 (v *ᵥ t₀) x (aux_sym_192 (B := b.B.up h) q.1 q.2 p')}).mono (by
          rintro _ ⟨_, ⟨γ, -, δ, -, p₀, e, rfl⟩, x, w, rfl⟩
          rw [show p₀ = p' from e] at w
          exact ⟨(γ, δ), congrArg _ (Set.ext fun z => ⟨aux_sym_1626 x z _ w, w.move l1⟩)⟩))
      (by rintro _ ⟨_, -, x, w, rfl⟩; exact (h_step_19273 l x w.1 u).1.1) fun w hw => by
        obtain ⟨c1, -, x, c, x', d, q⟩ := h_step_19319 w hw
        obtain ⟨w₀, e, o, -⟩ := aux_mem_lem_1600 a (Set.singleton_subset_iff.2 c1) c
        rw [show w₀ = w from e] at o
        exact ⟨_, ⟨x', d, x, q, rfl⟩, aux_subset_lem_64 (Set.singleton_subset_iff.2 ((L l x).2 q.1).1) o⟩
    obtain ⟨z, aux_sym_7014, aux_sym_619, -, aux_sym_2634, aux_sym_6603⟩ := aux_decl_55 a x₀.lv aux_sym_8424 l1 b.𝒟.symm h3 (fun l x u v => (h_step_19273 l x u v).1.1) (aux_sym_3806 a.G (f b).aux_sym_251).empty aux_sym_5928
      w.1 u r.1 s0 (aux_sym_2832.mem_of_complex_lem_189 _ _ r.1) aux_sym_5944 (aux_sym_2832.aux_lem_18486 (aux_sym_2832.of_complex_lem_416 h_step_27540 (aux_lem_6701 (S := (f b).aux_sym_251) a.G r.1)) ((f b).spec.least p r.1).1.2)
    have aux_sym_2778 := aux_sym_3 p r.1 p' r.2.1 z aux_sym_619 x' d (w.move l1 aux_sym_7014)
    have y2 := (h_step_19273 _ z aux_sym_2634 (le_inf u le_sup_right)).2
    have h_step_28263 := mono (S := (f b).aux_sym_251) a.G aux_sym_6603
    have aux_sym_9215 := (aux_eq_lem_6353 (S := (f b).aux_sym_251) (K := K) a.G a.k r.1).trans (((a.k.hRK _ _ _ _ _ n0 n0).2.2.2 K K2).2 aux_sym_5953)
    exact (by omega : ∀ s s' k u d o e, s' + k = s + u → d + u = k → o ≤ d → o = e → s' + e ≤ s) _ _ _ _ _ _ _ aux_sym_2778 y2 h_step_28263 aux_sym_9215
end AuxNs1671
