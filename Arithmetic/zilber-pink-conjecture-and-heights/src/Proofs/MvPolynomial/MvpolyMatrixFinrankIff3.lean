import Proofs.Matrix.MatrixRingHomComplex14
import Proofs.Scheme.SchemeNumberFieldMvpoly10
import Proofs.MvPolynomial.MvpolyMatrixFinrank36

set_option autoImplicit false
noncomputable section
namespace AuxNs5875
open AuxNs1671 aux_sym_6671 aux_sym_6671.L AuxNs1671.L AuxNs1671.AuxNs6218 aux_sym_9078.F AuxNs1671.AuxNs576 MvPolynomial Module Matrix
open aux_sym_9078 (aux_sym_5591)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_lem_32898 (a : AuxStruct182) (x₀ : AuxStruct44) (aux_sym_3798 : auxDef_4049) (aux_sym_8424 : auxDef_6380) (l1 : finrankDef_40) (aux_sym_6281 : finrankDef_73) (sg : complexDef_334) (aux_sym_7193 : auxDef_11857) {k : ℕ} (aux_sym_1403 : AuxNs5269.auxDef_4306 k)
    (rel : AuxNs5269.subfieldComplexDef_15 k) (aux_sym_6643 : AuxNs5269.iUnionDef_5 k) (al : AuxNs5269.auxDef_11638 k) {S : aux_sym_10109} {g M : ℕ} (lv : AuxNs893.AuxNs34 k g M) (h3 : 3 ∣ M) {b : aux_sym_6119 g M} {E' E₂ : AuxStruct54} {e'}
    {h : aux_sym_2902.auxDef_688 (E := E') e'} {e₂} (h₂ : aux_sym_2902.auxDef_688 (E := E₂) e₂) {l : b.B.L b.r} {𝔮 h_step_15204 aux_sym_2540} {aux_sym_993 : aux_sym_2832.AuxNs462 g b.r M aux_sym_2540} {t c} (fb : aux_sym_4940 S b)
    (h_step_31102 : aux_sym_4940 S ⟨b.r, aux_sym_2540, aux_sym_993, b.B.up h⟩) {x₁} (n₁ : aux_sym_5787 l x₁) (q₁ : aux_sym_2832.aux_sym_7570 𝔮 x₁.1) (u : aux_sym_2832.aux_decl_215 g b.𝔲 ≤ l.1) (sc : Sc h e₂ l 𝔮 h_step_15204 aux_sym_2540 t c) :
    (∀ x, aux_sym_5787 l x → aux_sym_2832.aux_sym_7570 𝔮 x.1 → aux_sym_5355 l x = aux_sym_5355 l x₁ ∧ ∃ x', aux_sym_9112 l h_step_15204 t x x') ∧ ∃ R : fb.aux_sym_251.AuxNs297 h_step_31102.aux_sym_251, R.lam + finrank ℚ b.𝔲 = aux_sym_5355 l x₁ ∧
      ∀ p p', R.R p p' ↔ p ∈ b.B.X b.r ∧ p' ∈ (b.B.up h).X b.r ∧ ∃ x ∈ aux_sym_1032 M {p}, ∃ x' ∈ aux_sym_1032 (B := b.B.up h) M {p'},
        aux_sym_2832.aux_sym_7570 𝔮 x.1 ∧ aux_sym_9112 l h_step_15204 t x x' := by
  replace al := al g M lv
  replace aux_sym_6643 := aux_sym_6643 g M lv
  replace aux_sym_1403 := aux_sym_1403 g M lv
  replace rel := rel g M lv
  have M0 := lv.1
  have s := sc.sl
  have bs := fun D => ((S.C D).base M M0 h3).1
  have L := (l1 g b.r b.B).2
  have u₁ := le_inf_iff.1 s.le.2.2.2
  have ex : ∀ x, aux_sym_5787 l x → aux_sym_2832.aux_sym_7570 𝔮 x.1 → ∃ x', aux_sym_9112 l h_step_15204 t x x' := fun x n q =>
    let ⟨T', a1, a2, _⟩ := s.ex _ q
    let ⟨y', aux_sym_8407, aux_sym_6691⟩ := sc.aux_sym_6069 _ n.2
    ⟨(T', y'), n, a1, a2, aux_sym_8407, aux_sym_6691⟩
  have aux_sym_9701 : ∀ x, aux_sym_5787 l x → aux_sym_2832.aux_sym_7570 𝔮 x.1 → aux_sym_5355 l x = aux_sym_5355 l x₁ := fun x n q => by
    obtain ⟨x', w⟩ := ex x n q
    obtain ⟨x'', w'⟩ := ex x₁ n₁ q₁
    have e2 := (a.l.fld_1646 g b.r _ _ _ b.𝔲 _ _ _ s u q w.2.1 w.2.2.1).2.1
    have aux_sym_755 := (a.l.fld_1646 g b.r _ _ _ b.𝔲 _ _ _ s u q₁ w'.2.1 w'.2.2.1).2.1
    have aux_sym_6595 := q.aux_eq_lem_13396 a.l q₁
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
    ∃ x ∈ aux_sym_1032 M {p}, ∃ x' ∈ aux_sym_1032 (B := b.B.up h) M {p'}, aux_sym_2832.aux_sym_7570 𝔮 x.1 ∧ aux_sym_9112 l h_step_15204 t x x'
  have cl : aux_sym_223 (b.B.X b.r ×ˢ (b.B.up h).X b.r) (mvpolyComplexCoeffDef_14 (fun x (i : _ × _) => b.θ S x.1 i.1 * b'.θ S x.2 i.2) aux_sym_4014) {p | R p.1 p.2} := by
    obtain ⟨𝔥, G, -, -, h_step_39911, aux_sym_8248⟩ := sc.two
    have := rel h3 b.r _ _ b.𝒟 aux_sym_993 b.B (b.B.up h) E₂ e₂ 𝔥 G _ _ _ _ _ _ aux_sym_4014 h₂ (bs _) (bs _) le_rfl (fun y => aux_sym_7193 _ _ M y M0 h3)
      (fun y => aux_sym_7193 _ _ M y M0 h3) fun Y hY => by
        obtain ⟨T, T', e, a1, a2, a3⟩ := (h_step_39911 Y).1 hY
        refine ⟨T, T', e, fun Z z Z' z' => (h_step_39911 _).2 ⟨Z, Z', rfl, a1.aux_lem_26489.1 (aux_sym_2832.aux_subset_lem_45 (u.trans s.le.1) _ z),
          a2.aux_lem_26489.1 (aux_sym_2832.aux_subset_lem_45 u₁.1 _ z'), z'.1, ?_⟩⟩
        simpa using sub_mem (add_mem (aux_sym_2832.aux_lem_27600 u₁.2 z'.2) a3.2) (aux_sym_2832.aux_lem_27600 u z.2)
    simp only [aux_sym_8248] at this
    convert this using 1
    exact Set.ext fun p => and_assoc.symm
  have h_step_55972 := ((sg _ _ _ _ _ _ _ _ _ _ fb.model h_step_31102.model).2 aux_sym_4014 _ fun p q => ⟨q.1, q.2.1⟩).1 cl
  have ad := fun (b : aux_sym_6119 g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have h_step_36735 : ∀ (b : aux_sym_6119 g M) (φ : aux_sym_4940 S b), ∀ p ∈ b.B.X b.r, ∀ x ∈ aux_sym_1032 M {p}, x ∈ b.B.X b.r ∧ φ.aux_sym_251.sd p + finrank ℚ b.𝔲 = aux_sym_5355 (aux_sym_2974 b.𝔲 x) x := by
    rintro b φ p hp _ ⟨γ, c, δ, d, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    obtain ⟨t1, -, t2⟩ := aux_eq_lem_825 aux_sym_8424 l1 b.𝒟.symm (aux_sym_2832.aux_sym_9218 a.l c) (aux_sym_10111 x₀.lv _ h3 d) hp
    exact ⟨t1, (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _) _ p (((l1 g b.r b.B).2 _ p).1 (ad b p hp)).1 le_sup_right).2.trans t2.symm⟩
  have aux_sym_3 : ∀ p ∈ b.B.X b.r, ∀ p' ∈ (b.B.up h).X b.r, ∀ x ∈ aux_sym_1032 M {p}, ∀ x' ∈ aux_sym_1032 (B := b.B.up h) M {p'}, aux_sym_2832.aux_sym_7570 𝔮 x.1 → aux_sym_9112 l h_step_15204 t x x' →
      h_step_31102.aux_sym_251.sd p' + aux_sym_5355 (l ⊓ aux_sym_2974 b.𝔲 x) x = fb.aux_sym_251.sd p + finrank ℚ b.𝔲 := fun p hp p' hp' x c x' d q w => by
    have aux_sym_2778 := (aux_sym_6281 g b.r b.B _ _ h l _ _ b.𝔲 _ _ x x' s u q w).1
    have y2 := (h_step_36735 b fb p hp x c).2
    have h_step_28263 : h_step_31102.aux_sym_251.sd p' + finrank ℚ aux_sym_2540 = aux_sym_5355 (aux_sym_2974 aux_sym_2540 x') x' := (h_step_36735 b' h_step_31102 p' hp' x' d).2
    omega
  have aux_sym_6587 : finrank ℚ b.𝔲 ≤ aux_sym_5355 l x₁ := by
    obtain ⟨-, c1, c2, -⟩ := (l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x₁ (((L l x₁).2 n₁).2.1 ((L l x₁).2 n₁).1)
    have := (((L l x₁).2 n₁).2.2.2 _ c1).2.2.1
    rwa [inf_eq_right.2 (show (aux_sym_2832.aux_decl_215 g b.𝔲, ⊥) ≤ l from ⟨u, bot_le⟩), c2] at this
  have aux_sym_3042 : ∀ x z, aux_sym_2832.aux_sym_7570 𝔮 x.1 → z ∈ aux_sym_179 l x → aux_sym_2832.aux_sym_7570 𝔮 z.1 := fun x z q m => q.aux_lem_26489.1 (aux_sym_2832.aux_subset_lem_45 s.le.1 _ m.1)
  refine ⟨fun x n q => ⟨aux_sym_9701 x n q, ex x n q⟩,
    ⟨R, aux_sym_5355 l x₁ - finrank ℚ b.𝔲, fun p p' r => ⟨r.1, r.2.1, ?_, ?_, ?_⟩, h_step_55972⟩, Nat.sub_add_cancel aux_sym_6587, fun _ _ => Iff.rfl⟩
  · intro c₀ c
    obtain ⟨t₁, -, t2, aux_sym_9222⟩ := aux_eq_lem_11557 (S := fb.aux_sym_251) (S' := h_step_31102.aux_sym_251) (R := R) h_step_55972
    have sep := (aux_sym_1403 b.r aux_sym_2540 aux_sym_993 h3 (b.B.up h) _ _ _ (bs _)).2
    choose! φ hφ using ex
    refine (a.G.f.fld_2850 _ (of_complex_lem_160 _)).2.1 _ ((Set.countable_range fun q : aux_sym_9078.aux_sym_5458 (g + b.r) × aux_sym_5527 b.B.D.n =>
      b'.θ S (φ (aux_sym_192 q.1 q.2 p)) c / b'.θ S (φ (aux_sym_192 q.1 q.2 p)) c₀).mono ?_)
    rintro _ ⟨σ, hσ, rfl⟩
    have hq : ∀ z ∈ aux_sym_4014, σ z = z := fun z q => hσ z (le_sup_left (a := aux_sym_4014) q)
    obtain ⟨p₁, c1, -⟩ := h_step_31102.spec.aux_sym_7594 σ (hq _ (aux_sym_2832.iff_of_complex_lem_70.2 h_step_31102.alg)) p' r.2.1
    obtain ⟨k, hk⟩ := Function.ne_iff.1 (fb.model.ne p r.1)
    have aux_sym_5270 : σ (b.θ S p k) ≠ 0 := (map_ne_zero σ).2 hk
    obtain ⟨-, -, _, ⟨γ, -, δ, -, p₀, e, rfl⟩, x', d, q, w⟩ := aux_sym_9222 σ (fun z q => hq z (t2 q)) p p' p p₁ r ⟨r.1, r.1, b.θ S p k / σ (b.θ S p k),
      div_ne_zero hk aux_sym_5270, funext fun i => by
        have : σ (b.θ S p i / b.θ S p k) = b.θ S p i / b.θ S p k := hσ _ (le_sup_right (a := aux_sym_4014) (Subfield.subset_closure ⟨k, i, rfl⟩))
        rw [map_div₀, div_eq_div_iff aux_sym_5270 hk] at this
        show b.θ S p i = b.θ S p k / σ (b.θ S p k) * σ (b.θ S p i)
        rw [div_mul_eq_mul_div, eq_div_iff aux_sym_5270, ← this, mul_comm]⟩ c1
    rw [show p₀ = p from e] at w q
    have w' := hφ _ w.1 q
    have aux_sym_3582 : x' ∈ (b.B.up h).X b.r := ⟨w.2.1.1, w.2.2.2.1.1⟩
    obtain ⟨p₂, e₂', o, -⟩ := aux_mem_lem_1600 a (Set.singleton_subset_iff.2 c1.2.1) d
    rw [show p₂ = p₁ from e₂'] at o
    have nu := ((l1 g b.r (b.B.up h)).1 aux_sym_2540 aux_sym_993.symm x' aux_sym_3582).2.1
    have aux_sym_7014 := (sep x' aux_sym_3582 p₁ c1.2.1).2 (aux_subset_lem_64 (Set.singleton_subset_iff.2 (((l1 g b.r _).2 _ _).2 nu).1) o)
    have h_step_51267 := (a.l.fld_1646 g b.r _ _ _ b.𝔲 _ _ _ s u q w.2.1 w.2.2.1).2.2.le ⟨w'.2.1, w.2.2.1.aux_lem_26489.2 w'.2.2.1⟩
    have e2 := (aux_sym_6281 g b.r b.B _ _ h l _ _ b.𝔲 _ _ _ x' s u q w).2.2 _ w'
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
  · obtain ⟨hp, hp', x, c, x', d, q, w⟩ := r
    have aux_sym_2778 := aux_sym_3 p hp p' hp' x c x' d q w
    have y2 := (((L l x).2 w.1).2.2.2 _ ((L _ x).1 (ad b x (h_step_36735 b fb p hp x c).1)).1).2.2.1
    have h_step_28263 := aux_sym_9701 x w.1 q
    exact (by omega : ∀ s s' k u m m', s' + k = s + u → k ≤ m → m = m' → u ≤ m' → s ≤ s' + (m' - u)) _ _ _ _ _ _ aux_sym_2778 y2 h_step_28263 aux_sym_6587
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 (h_step_31102.model.ne p' r.2.1)
    have := of_complex_lem_160 (b'.θ S p')
    obtain ⟨K, K1, K2, aux_sym_5953⟩ : ∃ K : Subfield ℂ, IsAlgClosed K ∧ aux_sym_2832.aux_sym_4696 aux_sym_4014 (b'.θ S p') ≤ K ∧ ∀ t ∈ K, IsAlgebraic (aux_sym_2832.aux_sym_4696 aux_sym_4014 (b'.θ S p')) t :=
      ⟨(algebraicClosure (aux_sym_2832.aux_sym_4696 aux_sym_4014 (b'.θ S p')) ℂ).toSubfield, (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed,
        fun z q => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨z, q⟩ : aux_sym_2832.aux_sym_4696 aux_sym_4014 (b'.θ S p'))), fun _ q => mem_algebraicClosure_iff.1 q⟩
    have n0 := fb.model.ne p r.1
    have s0 := aux_lem_22222 (S := fb.aux_sym_251) (K := K) a.G r.1
    have h_step_27540 : aux_sym_4014 ≤ K := le_sup_left.trans K2
    have h_step_19319 : ∀ w ∈ fb.aux_sym_251.aux_decl_322 K p, R w p' := fun w hw => by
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
    have aux_sym_1626 : ∀ x z x', aux_sym_9112 l h_step_15204 t x x' → aux_sym_9112 l h_step_15204 t z x' → z ∈ aux_sym_179 l x := fun x z x' c d =>
      ⟨⟨d.1.1.1, by simpa using sub_mem c.2.1.2 d.2.1.2⟩, d.1.2.1, by simpa using sub_mem c.2.2.2.1.2 d.2.2.2.1.2⟩
    obtain ⟨_, ⟨x', d, x, ⟨q, w⟩, rfl⟩, aux_sym_5944⟩ := aux_sym_5928 _ {Z | ∃ x' ∈ aux_sym_1032 (B := b.B.up h) M {p'}, ∃ x, (aux_sym_2832.aux_sym_7570 𝔮 x.1 ∧ aux_sym_9112 l h_step_15204 t x x') ∧ Z = aux_sym_1032 M (aux_sym_179 l x)} s0
      ((Set.countable_range fun q : aux_sym_9078.aux_sym_5458 (g + b.r) × aux_sym_5527 b.B.E.n =>
        aux_sym_1032 M {x | aux_sym_9112 l h_step_15204 t x (aux_sym_192 (B := b.B.up h) q.1 q.2 p')}).mono (by
          rintro _ ⟨_, ⟨γ, -, δ, -, p₀, e, rfl⟩, x, ⟨-, w⟩, rfl⟩
          rw [show p₀ = p' from e] at w
          exact ⟨(γ, δ), congrArg _ (Set.ext fun z => ⟨aux_sym_1626 x z _ w, w.move l1⟩)⟩))
      (by rintro _ ⟨_, -, x, w, rfl⟩; exact (h_step_19273 l x w.2.1 u).1.1) fun w hw => by
        obtain ⟨c1, -, x, c, x', d, q⟩ := h_step_19319 w hw
        obtain ⟨w₀, e, o, -⟩ := aux_mem_lem_1600 a (Set.singleton_subset_iff.2 c1) c
        rw [show w₀ = w from e] at o
        exact ⟨_, ⟨x', d, x, q, rfl⟩, aux_subset_lem_64 (Set.singleton_subset_iff.2 ((L l x).2 q.2.1).1) o⟩
    obtain ⟨z, aux_sym_7014, aux_sym_619, -, aux_sym_2634, aux_sym_6603⟩ := aux_decl_55 a x₀.lv aux_sym_8424 l1 b.𝒟.symm h3 (fun l x u v => (h_step_19273 l x u v).1.1) (aux_sym_3806 a.G fb.aux_sym_251).empty aux_sym_5928
      w.1 u r.1 s0 (aux_sym_2832.mem_of_complex_lem_189 _ _ r.1) aux_sym_5944 (aux_sym_2832.aux_lem_18486 (aux_sym_2832.of_complex_lem_416 h_step_27540 (aux_lem_6701 (S := fb.aux_sym_251) a.G r.1)) (fb.spec.least p r.1).1.2)
    have aux_sym_2778 := aux_sym_3 p r.1 p' r.2.1 z aux_sym_619 x' d (aux_sym_3042 _ _ q aux_sym_7014) (w.move l1 aux_sym_7014)
    have y2 := (h_step_19273 _ z aux_sym_2634 (le_inf u le_sup_right)).2
    have h_step_28263 := mono (S := fb.aux_sym_251) a.G aux_sym_6603
    have aux_sym_9215 := (aux_eq_lem_6353 (S := fb.aux_sym_251) (K := K) a.G a.k r.1).trans (((a.k.hRK _ _ _ _ _ n0 n0).2.2.2 K K2).2 aux_sym_5953)
    exact (by omega : ∀ s s' k u d o e, s' + k = s + u → d + u = k → o ≤ d → o = e → s' + e ≤ s) _ _ _ _ _ _ _ aux_sym_2778 y2 h_step_28263 aux_sym_9215
end AuxNs5875
