import Proofs.General.AuxDefs36

namespace aux_sym_5167.AuxNs2369.aux_sym_126
open CategoryTheory AlgebraicGeometry AuxNs409 AuxStruct314 IntermediateField

namespace AuxNs6699
variable {E K : Type} [Field E] [Field K] [Algebra E K] {W W' : ValuationSubring K} {s s' : K} {a a' : E}

theorem aux_sym_208 (o : Over E W) (h : W.valuation (s - algebraMap E K a) < 1) : s ∈ W := by
  simpa using add_mem ((W.valuation_le_one_iff _).1 h.le) (o a)

theorem mul (o : Over E W) (h : W.valuation (s - algebraMap E K a) < 1) (h' : W.valuation (s' - algebraMap E K a') < 1) :
    W.valuation (s * s' - algebraMap E K (a * a')) < 1 := by
  rw [show s * s' - algebraMap E K (a * a') = s * (s' - algebraMap E K a') + algebraMap E K a' * (s - algebraMap E K a) by
    rw [map_mul]; ring]
  refine W.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  exacts [(mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (aux_sym_208 o h))).trans_lt h',
    (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (o _))).trans_lt h]

theorem aux_lt_lem_3 (n : s ≠ 0) (h : s⁻¹ ∈ W) : ¬ W.valuation s < 1 := fun e => by
  have := (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 h)).trans_lt e
  rw [← map_mul, inv_mul_cancel₀ n, map_one] at this
  exact this.false

theorem aux_sym_117 (o : Over E W) (h : W.valuation (s - algebraMap E K a) < 1) : W.valuation s < 1 ↔ a = 0 := by
  refine ⟨fun e => by_contra fun n => aux_lt_lem_3 (W := W) (s := algebraMap E K a) (by simpa using n)
    (by simpa using o a⁻¹) ?_, fun e => by simpa [e] using h⟩
  simpa using W.valuation.map_sub_lt e h

theorem eq (o : Over E W) (o' : Over E W') (S : Set K)
    (h : ∀ s ∈ S, ∃ a, W.valuation (s - algebraMap E K a) < 1 ∧ W'.valuation (s - algebraMap E K a) < 1)
    (l : ∀ f ∈ W', ∃ s ∈ Algebra.adjoin E S, s ≠ 0 ∧ s⁻¹ ∈ W' ∧ s * f ∈ Algebra.adjoin E S) : W = W' := by
  have H : ∀ s ∈ Algebra.adjoin E S, ∃ a, W.valuation (s - algebraMap E K a) < 1 ∧
      W'.valuation (s - algebraMap E K a) < 1 := fun s hs => by
    induction hs using Algebra.adjoin_induction with
    | mem s hs => exact h s hs
    | algebraMap a => exact ⟨a, by simp, by simp⟩
    | add s s' _ _ h h' =>
      obtain ⟨a, h1, h2⟩ := h
      obtain ⟨a', aux_sym_5336, aux_sym_5555⟩ := h'
      refine ⟨a + a', ?_⟩
      rw [map_add, add_sub_add_comm]
      exact ⟨W.valuation.map_add_lt h1 aux_sym_5336, W'.valuation.map_add_lt h2 aux_sym_5555⟩
    | mul s s' _ _ h h' =>
      obtain ⟨a, h1, h2⟩ := h
      obtain ⟨a', aux_sym_5336, aux_sym_5555⟩ := h'
      exact ⟨a * a', mul o h1 aux_sym_5336, mul o' h2 aux_sym_5555⟩
  have k : ∀ f ∈ W', f ∈ W ∧ (W'.valuation f < 1 → W.valuation f < 1) := fun f hf => by
    obtain ⟨s, hs, n, u, r⟩ := l f hf
    obtain ⟨a, h1, h2⟩ := H s hs
    obtain ⟨c, aux_sym_5336, aux_sym_5555⟩ := H _ r
    have e : W.valuation (s * f) = W.valuation f := by
      rw [map_mul, le_antisymm ((W.valuation_le_one_iff _).2 (aux_sym_208 o h1))
        (le_of_not_gt fun e => aux_lt_lem_3 n u ((aux_sym_117 o' h2).2 ((aux_sym_117 o h1).1 e))), one_mul]
    rw [← W.valuation_le_one_iff, ← e, W.valuation_le_one_iff]
    refine ⟨aux_sym_208 o aux_sym_5336, fun v => (aux_sym_117 o aux_sym_5336).2 ((aux_sym_117 o' aux_sym_5555).1 ?_)⟩
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((W'.valuation_le_one_iff _).2 (aux_sym_208 o' h2))).trans_lt v
  refine le_antisymm (fun g hg => by_contra fun n => ?_) fun f hf => (k f hf).1
  have aux_sym_6713 : g ≠ 0 := by rintro rfl; exact n (zero_mem _)
  refine aux_lt_lem_3 (inv_ne_zero aux_sym_6713) (by rwa [inv_inv]) ((k _ ((W'.mem_or_inv_mem g).resolve_left n)).2 ?_)
  rw [← W'.valuation_le_one_iff, not_le] at n
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ n

end AuxNs6699

theorem AuxNs6699 : auxDef_8985 := by
  intro b Φ E _ _ φ
  obtain ⟨p1, p2, aux_sym_838⟩ := b.fld_667 E φ.C
  obtain ⟨r1, r2⟩ := b.fld_1574 _ _ φ.i
  obtain ⟨⟨τ, hτ, -⟩, e, he⟩ := b.aux_sym_9771 E φ.C
  have back : ∀ (x : φ.C.AuxStruct13) W, W.toSubring = aux_sym_5398 x.aux_decl_415 → AuxNs3351 φ.q W (x.1 ≫ φ.i) := fun x W h => by
    refine ⟨fun a => h.ge (p2 a _), fun f a hf => ?_⟩
    obtain ⟨f', h1, -, -, h2⟩ := r2 x.aux_decl_415 f (hf.imp fun _ e => e.1)
    exact ⟨f', h1, ((b.aux_sym_597 E φ.C _ W h).1 _).1 ((aux_sym_838 x f' a).1 ((h2 E x.1 a rfl).1 hf))⟩
  refine ⟨⟨by rw [Category.assoc, φ.isPullback.w, ← Category.assoc, p1], ?_, ⟨⟨τ, hτ⟩⟩, (b.fld_2316 Φ E φ).2⟩,
    fun x y h => Subtype.ext (φ.isPullback.hom_ext h (by rw [x.2, y.2])), fun p => ⟨fun h =>
      ⟨⟨φ.isPullback.lift p (𝟙 _) (by rw [h, Category.id_comp]), φ.isPullback.lift_snd _ _ _⟩,
        φ.isPullback.lift_fst _ _ _⟩, ?_⟩, fun x W => ⟨fun h => ?_, back x W⟩⟩
  · obtain ⟨χ, hχ⟩ := Φ.aux_lem_7012 (aux_sym_234 φ.q)
    obtain ⟨t, ρ, h⟩ := (b.fld_1438 Φ E φ χ.toAuxStruct203).1 hχ
    rw [eq_top_iff, ← ((b.fld_1438 Φ E φ χ.toAuxStruct203).2 t ρ h).1.2]
    exact adjoin.mono _ _ _ (by rintro _ ⟨a, rfl⟩; exact ⟨_, h.2.2 a⟩)
  · rintro ⟨x, rfl⟩
    rw [Category.assoc, φ.isPullback.w, ← Category.assoc, x.2, Category.id_comp]
  obtain ⟨χ, hχ⟩ := Φ.aux_lem_7012 (φ.i x.aux_decl_415)
  have g : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ χ.U := (genericPoint_specializes x.aux_decl_415).mem_open (φ.i ⁻¹ᵁ χ.U).2 hχ
  obtain ⟨t, ρ, k⟩ := (b.fld_1438 Φ E φ χ.toAuxStruct203).1 (r1.symm.subst (motive := (· ∈ χ.U)) g)
  obtain ⟨-, aux_sym_5336, aux_sym_5555, -⟩ := (b.fld_1438 Φ E φ χ.toAuxStruct203).2 t ρ k
  have h' := back x _ (he x.aux_decl_415).1
  obtain ⟨ψ, hψ, -⟩ := (b.fld_782 Φ.X _ φ.q).1
  have un : ∀ f z z', algHomDef_4 φ.q f z → algHomDef_4 φ.q f z' → z = z' := fun f z z' h h' =>
    ((hψ _ _).1 h).2.symm.trans ((hψ _ _).1 h').2
  rw [AuxNs6699.eq h.1 h'.1 (Set.range ρ) ?_ fun f hf => ?_, (he _).1]
  · rintro _ ⟨c, rfl⟩
    obtain ⟨d, hd⟩ := ((b.fld_1671 Φ.X).2.2 _ χ.mem c _ hχ).1
    obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := h.2 (χ.ι c) _ ⟨d, hd, rfl⟩
    obtain ⟨w', aux_sym_9490, aux_sym_4648⟩ := h'.2 (χ.ι c) _ ⟨d, hd, rfl⟩
    exact ⟨_, un _ _ _ aux_sym_3055 (k.2.2 c) ▸ aux_sym_2416, un _ _ _ aux_sym_9490 (k.2.2 c) ▸ aux_sym_4648⟩
  · obtain ⟨s, s1, s2, aux_sym_7098, aux_sym_9858⟩ := ((b.sections' E φ.C.X φ.C.hom _ g).2.2 aux_sym_5336).1 x.aux_decl_415 hχ f ((he _).1.le hf)
    exact ⟨s, aux_sym_5555.ge s1, s2, (he _).1.ge aux_sym_7098, aux_sym_5555.ge aux_sym_9858⟩

end aux_sym_5167.AuxNs2369.aux_sym_126
