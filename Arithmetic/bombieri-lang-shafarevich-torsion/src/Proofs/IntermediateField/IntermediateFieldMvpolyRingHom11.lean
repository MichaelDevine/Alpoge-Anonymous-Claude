import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom3
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem7
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly13
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom7

set_option autoImplicit false
namespace AuxNs2186.AuxNs2987
open MvPolynomial hiding funext
open IntermediateField Set AuxNs2186.AuxNs2720
open Filter hiding map
open aux_sym_4033.aux_sym_7037 (auxDef_11332 aux_sym_9507)
section
variable {ι ι' σ : Type} [Fintype ι] [Fintype ι'] [Fintype σ] {n s r m C N : ℕ} {y : ι → ℂ} {y' : ι' → ℂ}
theorem of_mvpoly_complex_lem_22 (h : ∀ t, aux_sym_9507 n y t → aux_sym_9507 n y' t) {P : MvPolynomial σ ℂ} (c : aux_sym_2554 n y P) : aux_sym_2554 n y' P := c.imp fun _ q => ⟨fun w => h _ (q.1 w), q.2⟩
theorem of_complex_lem_614 (h : ∀ t, aux_sym_9507 n y t → aux_sym_9507 n y' t) {η : Fin s ⊕ Fin r → ℂ} {f : ℂ} (c : aux_sym_5800 n y η m f) : aux_sym_5800 n y' η m f := by
  obtain ⟨a, η', q, χ, A, B, i, v, h1, h2, h3, h4, h5, aux_sym_10106, h7⟩ := c
  exact ⟨a, η', q, χ, A, B, i, v, fun l => h _ (h1 l), fun o => ⟨h _ (h2 o).1, (h2 o).2⟩, h3, of_mvpoly_complex_lem_22 h h4, of_mvpoly_complex_lem_22 h h5, of_mvpoly_complex_lem_22 h aux_sym_10106, h7⟩
theorem aux_sym_192 (grw : AuxNs2186.auxDef_9543) {L : Type} [Field L] [CharZero L] (y₀ : Fin 0 → L) (z : ι → L) (t : L) : aux_sym_9507 n (Sum.elim y₀ z) t → aux_sym_9507 n z t :=
  ((grw L _ (Sum.elim y₀ z) t).1 _ z (Equiv.emptySum _ _).toEmbedding n n le_rfl (funext (Sum.forall.2 ⟨fun i => i.elim0, fun _ => rfl⟩))).2.2.1
variable {F L : Type} [Field F] [Field L] [Algebra F L] (φ : L →+* ℂ)
theorem aux_sym_154 (wd : aux_sym_4033.aux_sym_7037.mvpolyEventuallyFilterDef_2) (grw : AuxNs2186.auxDef_9543) {x : σ → L} {t : L} (h : t ∈ adjoin F (range x)) : ∀ᶠ T : Finset F in atTop, ∀ᶠ n in atTop,
    ∀ (a : Fin n → F) (s : T ↪ Fin n), (∀ c, a (s c) = c) → auxDef_11332 n (Sum.elim (φ ∘ algebraMap F L ∘ a) (φ ∘ x)) (φ t) :=
  (AuxNs2186.AuxNs2381.aux_sym_10745 h).mono fun T ⟨P, Q, p, q⟩ => ((wd _ P 0).2.1.and (wd _ Q 0).2.1).mono fun n w a s hs =>
    ((grw ℂ _ (φ ∘ AuxNs2186.AuxNs2381.aux_sym_822 T x) (φ t)).1 _ _ (s.sumMap (.refl _)) n n le_rfl (funext (Sum.forall.2 ⟨fun c => congrArg (φ ∘ algebraMap F L) (hs c), fun _ => rfl⟩))).2.1
      ⟨φ (aeval (AuxNs2186.AuxNs2381.aux_sym_822 T x) P), (_root_.map_ne_zero φ).2 p, ⟨P, w.1, (comp_aeval_apply _ φ.toIntAlgHom P).symm⟩, Q, w.2,
        (comp_aeval_apply _ φ.toIntAlgHom Q).symm.trans ((congrArg φ q).trans (map_mul φ _ _))⟩
theorem aux_sym_62 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_7269 : aux_sym_9017.auxDef_10264) (aux_sym_734 : AuxNs2186.auxDef_6416) (aux_sym_1916 : AuxNs2186.mvpolyAlgHomComplexDef_6) (aux_sym_6366 : AuxNs2186.algHomEventuallyFilterDef) [CharZero F] [IsAlgClosed F] (y : ι → F) (e : ℕ → F)
    (aux_sym_624 : Algebra.IsAlgebraic (adjoin ℚ (range y ∪ range e)) F) (κ : Fin C → F) (ξ : Fin N → L) {η : Fin s ⊕ Fin r → ℂ} {f : Option (Fin r) → ℂ}
    (hy : aux_sym_10496 m (φ ∘ algebraMap F L ∘ κ) (φ ∘ ξ) η f) (no : ∀ᶠ n in atTop, ∀ z, z = Sum.elim (φ ∘ algebraMap F L ∘ y) (pre (φ ∘ algebraMap F L ∘ e) n) →
      ¬ ((∃ A ≠ 0, aux_sym_2554 n z A ∧ eval (fun l => f (some l) / f none) A = 0) ∨ ∃ o, aux_sym_5800 n z η m (f o))) : ∃ x, φ ∘ x = η ∧ GT.auxDef_13048 F (adjoin F (range x)) := by
  obtain ⟨aux_sym_6612, m0, aux_sym_1305, hη, hf⟩ := hy
  obtain ⟨W, χ, η, f, rfl, rfl, h_step_28952, hχ⟩ := aux_sym_8571 φ κ ξ (fun o => (hη o).2) hf
  have h1 : ∀ c, φ.comp (algebraMap F L) c = χ (algebraMap F W c) := fun c => by rw [hχ]; rfl
  have ind : AlgebraicIndependent F fun i => f (some i) / f none := algebraicIndependent_iff.2 fun A q => by_contra fun u =>
    ((((aux_sym_1916 F L φ _ y).2 _).2 e aux_sym_624 A).and no).exists.elim fun n c =>
      c.2 _ rfl (.inl ⟨_, fun z => u (MvPolynomial.map_injective _ (RingHom.injective _) (z.trans (map_zero _).symm)), c.1, (aux_sym_970 χ h1 _ (fun i => (map_div₀ χ _ _).symm) A).2 q⟩)
  have gt : GT.auxDef_13048 F W := of_option_lem_13 aux_sym_7649 aux_sym_7269 h_step_28952 (fun o => aux_sym_299 χ (Sum.forall.2 ⟨fun i => ⟨algebraMap F _ (κ i), (h1 _).symm⟩, fun i => ⟨⟨_, subset_adjoin F _ ⟨i, rfl⟩⟩, rfl⟩⟩) (hη o).1)
    ((_root_.map_ne_zero χ).1 aux_sym_1305) ind m0 fun fg D aux_sym_4243 o => by_contra fun q => by
      obtain ⟨n, hn, c⟩ := ((aux_sym_6366 F W χ _ y s r η m (f o) _ h_step_28952 aux_sym_624 (aux_sym_734 F W fg _ _ D aux_sym_4243 inferInstance m m0 _ q)).and no).exists
      subst hχ
      exact c _ rfl (.inr ⟨o, hn⟩)
  refine ⟨W.val ∘ η, by rw [hχ]; rfl, ?_⟩
  rw [show adjoin F (range (W.val ∘ η)) = W by rw [range_comp, ← adjoin_map, h_step_28952, ← AlgHom.fieldRange_eq_map, fieldRange_val]]
  exact gt
end

theorem aux_lem_27720 (wd : aux_sym_4033.aux_sym_7037.mvpolyEventuallyFilterDef_2) (tr : aux_sym_4033.aux_sym_7037.AuxNs228) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_7269 : aux_sym_9017.auxDef_10264) (aux_sym_1843 : aux_sym_9017.auxDef_13971) (aux_sym_10639 : aux_sym_9017.AuxNs8) (grw : AuxNs2186.auxDef_9543) (aux_sym_734 : AuxNs2186.auxDef_6416) (aux_sym_1916 : AuxNs2186.mvpolyAlgHomComplexDef_6)
    (aux_sym_6366 : AuxNs2186.algHomEventuallyFilterDef) : AuxNs2186.auxDef_12170 := by
  intro m C N s r e ξ η f
  by_contra no
  replace no := not_exists.1 no
  obtain ⟨Ω, F, L, _, _, _, _, _, _, _, _, _, _, φ, e₀, κ, ξ, he, -, rfl, -, aux_sym_624, h_step_9543⟩ := tow (Fin.elim0 : Fin 0 → ℂ) e ξ
  obtain ⟨e, rfl, aux_sym_624⟩ : ∃ e' : ℕ → F, φ ∘ algebraMap F L ∘ e' = e ∧ Algebra.IsAlgebraic (adjoin ℚ (range κ ∪ range e')) F := ⟨_, he, aux_sym_624⟩
  have fg : (⊤ : IntermediateField F L).FG := by
    rw [← h_step_9543]
    exact fg_adjoin_of_finite (finite_range ξ)
  choose x hx gt using fun i => aux_sym_62 φ aux_sym_7649 aux_sym_7269 aux_sym_734 aux_sym_1916 aux_sym_6366 κ e aux_sym_624 (aux_sym_139 C e i) ξ (η := η i) (f := f i) (m := m) (by_contra fun q => no i ⟨i, le_rfl, .inl q⟩)
    ((eventually_ge_atTop i).mono fun n l z q c => no n ⟨i, l, .inr (by
      subst q
      exact c.imp (fun ⟨A, a, b, d⟩ => ⟨A, a, of_mvpoly_complex_lem_22 (aux_sym_192 grw _ _) b, d⟩) fun ⟨o, b⟩ => .inl ⟨o, of_complex_lem_614 (aux_sym_192 grw _ _) b⟩)⟩)
  obtain ⟨i, j, ne, eq, h⟩ := fin x (aux_sym_1843 F L fg) gt fun W => aux_sym_10639 F L W fg
  obtain ⟨T, hT⟩ := (eventually_all.2 fun o => (aux_sym_154 φ wd grw (eq.ge (subset_adjoin F _ (mem_range_self o)))).and (aux_sym_154 φ wd grw (eq.le (subset_adjoin F _ (mem_range_self o))))).exists
  have al : ∀ c : F, ∀ᶠ n in atTop, aux_sym_9507 n (pre (φ ∘ algebraMap F L ∘ e) n) (φ (algebraMap F L c)) := fun c =>
    (((grw F _ κ c).2 e).2 (aux_sym_624.isAlgebraic c)).mono fun n q => ((tr _ F ℂ (φ.comp (algebraMap F L)) 0 n 0 (pre e n)).1 c).2 (aux_sym_192 grw _ _ _ q)
  have h' : ∀ᶠ n in atTop, η i = η j ∨ ∃ P, aux_sym_2554 n (pre (φ ∘ algebraMap F L ∘ e) n) P ∧ eval (η i) P = 0 ∧ eval (η j) P ≠ 0 := by
    rcases h with h | ⟨P, a, b⟩
    · exact .of_forall fun _ => .inl (by rw [← hx, ← hx, h])
    · have ev := fun i => aux_sym_970 φ (ψ := φ.comp (algebraMap F L)) (fun _ => rfl) (x i) (z := η i) (fun o => (congrFun (hx i) o).symm) P
      exact (((aux_sym_1916 F L φ _ κ).2 _).2 e aux_sym_624 P).mono fun n c => .inr ⟨_, of_mvpoly_complex_lem_22 (aux_sym_192 grw _ _) c, (ev i).2 a, mt (ev j).1 b⟩
  obtain ⟨n, ⟨⟨li, aux_sym_6083⟩, h_step_48776, hn⟩, q, a0, aux_sym_6784⟩ := ((((eventually_ge_atTop i).and (eventually_ge_atTop j)).and ((eventually_ge_atTop T.card).and h')).and
    ((eventually_all.2 fun o => (hT o).1.and (hT o).2).and ((al 0).and ((eventually_all_finset T).2 fun c _ => al c)))).exists
  obtain ⟨a, t, p, u⟩ := AuxNs2186.AuxNs2381.aux_sym_287 T h_step_48776
  refine no n ⟨i, li, .inr (.inr (.inr ⟨j, aux_sym_6083, ne, ⟨φ ∘ algebraMap F L ∘ a, fun l => ?_, fun o => ?_⟩, hn⟩))⟩
  · show aux_sym_9507 n _ (φ (algebraMap F L (a l)))
    exact (u l).elim (fun z => by rw [z]; exact a0) (aux_sym_6784 _)
  · rw [← hx i, ← hx j]
    exact ⟨(q o).1 a t p, (q o).2 a t p⟩
end AuxNs2186.AuxNs2987
