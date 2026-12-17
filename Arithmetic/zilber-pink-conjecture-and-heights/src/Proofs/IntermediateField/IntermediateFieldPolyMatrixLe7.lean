import Proofs.Polynomial.PolyIdealRingHomMem2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.AuxNs64.P
open aux_sym_6671.aux_sym_4702 IsLocalRing Finset
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext

section
variable {Ω : Type} [Field Ω] {K L : Subfield Ω} {w w' : ValuationSubring Ω} {N f f' p : ℕ} {x y : Ω}
theorem aux_le_lem_5420 (d : AuxNs6552 K L N) (e : ∀ a ∈ K, a ∈ w ↔ a ∈ w') (n : ¬ ∀ y ∈ L, y ∈ w ↔ y ∈ w') {x : Fin f → Ω} {x' : Fin f' → Ω}
    (h : AuxNs292 K L w x) (h' : AuxNs292 K L w' x') : f + f' ≤ N := by
  simpa using aux_sym_4494 Ω K L N d 2 ![w, w'] ![f, f'] (Fin.cons x (Fin.cons x' finZeroElim))
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ _ => id, fun a b => (e a b).1⟩,
      Fin.forall_fin_two.2 ⟨fun a b => (e a b).2, fun _ _ => id⟩⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => rfl, fun a => absurd a n⟩,
      Fin.forall_fin_two.2 ⟨fun a => absurd (fun y b => (a y b).symm) n, fun _ => rfl⟩⟩) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem of_prime_lem_85 (hp : p.Prime) (h : w.valuation p < 1) (hx : x ∈ L) (hw : x ∈ w) (a : ∃ a ∈ K, w.valuation (x ^ p - a) < 1)
    (b : ∀ b ∈ K, 1 ≤ w.valuation (x - b)) : AuxNs292 K L w fun i : Fin p => x ^ i.1 := by
  obtain ⟨a, a1, a2⟩ := a
  refine ⟨fun i => ⟨pow_mem hx _, pow_mem hw _⟩, fun c c1 c2 i => ?_⟩
  simpa using aux_sym_5845 hp h hw a1 a2 b (c := fun i => if h : i < p then c ⟨i, h⟩ else 0)
    (fun i => by by_cases e : i < p <;> simp [e, c1]) (by simpa [aux_sym_10448, sum_range] using c2) i i.2
theorem aux_lem_17946 (hy : y ∈ L) (hw : y ∈ w) (b : ∀ a ∈ K, 1 ≤ w.valuation (y - a)) : AuxNs292 K L w ![1, y] := by
  refine ⟨Fin.forall_fin_two.2 ⟨⟨one_mem _, one_mem _⟩, hy, hw⟩, fun c c1 c2 => ?_⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at c2
  have k := aux_sym_9905 (c1 1).2 fun u => (b _ (div_mem (neg_mem (c1 0).1) (c1 1).1)).not_gt (lt_of_eq_of_lt (congrArg _ (by
    have := (aux_iff_lem_1376.1 u).1
    field_simp
    ring)) (small c2 (aux_iff_lem_1376.1 u).2.2))
  exact Fin.forall_fin_two.2 ⟨by simpa using w.valuation.map_sub_lt c2 (small k hw), k⟩
end

variable {T : aux_sym_6157} {m m' : T.aux_sym_6412} {V : ValuationSubring ℂ} {p : ℕ} {w w' : ValuationSubring T.Ω} {κ : Type} [Field κ]
  {r : m.A V ⊤ →+* κ}
theorem aux_sym_4696 (R : aux_sym_6687 r) {L : Type} [Field L] (χ : m.A V ⊤ →+* L) (h : ∀ a, χ a = 0 ↔ a ∈ m.aux_sym_251 V ⊤) :
    ∃ e : κ →+* L, ∀ a, e (r a) = χ a := by
  choose a a' z q using aux_sym_4111 R
  have n : ∀ {a}, r a ≠ 0 → χ a ≠ 0 := fun z e => z ((R.1 _).2 ((h _).1 e))
  have k : ∀ y b b', r b' ≠ 0 → y * r b' = r b → χ (a y) / χ (a' y) = χ b / χ b' := fun y b b' z' e => by
    rw [div_eq_div_iff (n (z y)) (n z'), ← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub, h, ← R.1, map_sub, map_mul, map_mul, ← q, ← e]
    ring
  have aux_sym_5336 : ∀ b, χ (a (r b)) / χ (a' (r b)) = χ b := fun b => (k _ b 1 (by simp) (by simp)).trans (by simp)
  refine ⟨⟨⟨⟨fun y => χ (a y) / χ (a' y), by simpa only [map_one] using aux_sym_5336 1⟩, fun x y => ?_⟩, by simpa only [map_zero] using aux_sym_5336 0,
    fun x y => ?_⟩, aux_sym_5336⟩
  · exact (k _ (a x * a y) (a' x * a' y) (by simp [z]) (by simp only [map_mul, ← q]; ring)).trans (by
      simp only [map_mul, div_mul_div_comm])
  · exact (k _ (a x * a' y + a' x * a y) (a' x * a' y) (by simp [z]) (by simp only [map_add, map_mul, ← q]; ring)).trans (by
      simp only [map_add, map_mul, div_add_div _ _ (n (z x)) (n (z y))])
theorem aux_decl_353 (u' : m.AuxNs417 V w') {y : T.Ω} (h : ∃ a b : m.A V ⊤, b ∉ m.aux_sym_251 V ⊤ ∧ y * T.ι b.1 = T.ι a.1) : y ∈ w' :=
  h.elim fun a ⟨_, q⟩ => aux_lem_43 (u'.aux_sym_303 q.1) (by rw [mul_comm, q.2]; exact (u' a).1)
theorem aux_mem_lem_802 (t : aux_sym_4014) : aux_sym_5128 V fun K _ => ∀ u, aux_decl_458 T t ∈ aux_sym_10258 T K u := ⟨.adjoin ℚ {t.1}, IntermediateField.adjoin.finiteDimensional
  (mem_algebraicClosure_iff.1 t.2).isIntegral, fun _ l _ _ _ _ _ _ _ => Subfield.subset_closure
    ⟨_, .inl ⟨t, ⟨trivial, l (IntermediateField.mem_adjoin_simple_self _ _)⟩, rfl⟩, rfl⟩⟩
theorem mem_of_alg_hom_lem_45 (Φ : T.R ≃ₐ[aux_sym_4014] T.R) {u : Set T.R} (h : ∀ i, Φ (m.z i) ∈ u) (a : m.A V ⊤) : T.ι (Φ a.1) ∈ aux_sym_10258 T ⊤ u :=
  m.aux_sym_4136 (S := (aux_sym_10258 T ⊤ u).toSubring.comap (T.ι.comp (Φ : T.R →+* T.R))) (fun c _ => Subfield.subset_closure
    ⟨_, .inl ⟨c, ⟨trivial, trivial⟩, (Φ.commutes c).symm⟩, rfl⟩) (fun i => aux_mem_lem_1122 (h i)) a.2

theorem sum_eq_zero_lem_2 (G : AuxStruct77 m V p) {y : T.R} (h : T.aux_sym_235 1 y) : ∃ (N : ℕ) (c : ℕ → m.A V ⊤), (∀ i, T.aux_sym_235 (N - i) (c i).1) ∧
    (∃ i ≤ N, c i ∉ m.aux_sym_251 V ⊤) ∧ ∑ i ∈ range (N + 1), (c i).1 * y ^ i = 0 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨P, a, b, c⟩ := m.aux_decl_124 y
  choose d t t1 t2 using fun i => g.aux_decl_22 (coeff_mem_lem_58 (c i).1 (P.natDegree - i))
  obtain ⟨j, aux_sym_3336, aux_sym_7167⟩ := aux_sym_226 V (fun i : Fin (P.natDegree + 1) => (d i).1) ⟨.last _, fun z => by
    simpa [show d P.natDegree = 0 from Subtype.ext z, a.coeff_natDegree] using t2 P.natDegree⟩
  have e : ∀ i, algebraMap aux_sym_4014 T.R (d i / d j) * (t i).1 = algebraMap aux_sym_4014 T.R (d j)⁻¹ * (T.aux_sym_9676 (P.coeff i)).coeff (P.natDegree - i) :=
    fun i => by rw [t2, Algebra.smul_def, div_eq_inv_mul, map_mul, mul_assoc]
  refine ⟨P.natDegree, fun i => if h : i < P.natDegree + 1 then ⟨_, m.aux_sym_3826 (c := d i / d j) (aux_sym_7167 ⟨i, h⟩)⟩ * t i else 0, fun i => ?_,
    ⟨j, j.is_le, by
      have := t1 j
      rw [← one_mul (t j)] at this
      simp only [j.2, dif_pos, div_self (show d j ≠ 0 from fun z => aux_sym_3336 (congrArg _ z)), map_one]
      exact this⟩, ?_⟩
  · simp only
    split_ifs
    · simpa [← e] using aux_lem_10103 (alg_hom_lem_50 (d j)⁻¹) (coeff_lem_24 (P.coeff i) (P.natDegree - i))
    · exact fun s x => by simp
  have := congrArg (fun f => algebraMap aux_sym_4014 T.R (d j)⁻¹ * (T.aux_sym_9676 f).coeff P.natDegree) b
  simp only [Polynomial.eval_eq_sum_range, map_sum, map_mul, map_pow, aux_eq_lem_15515 h, Polynomial.monomial_pow, Polynomial.finsetSum_coeff,
    mul_sum, one_mul, map_zero, Polynomial.coeff_zero, mul_zero] at this
  refine (sum_congr rfl fun i k => ?_).trans this
  simp only [dif_pos (mem_range.1 k)]
  rw [Subring.coe_mul, e, mul_assoc, ← Polynomial.coeff_mul_monomial,
    Nat.sub_add_cancel (mem_range_succ_iff.1 k)]

theorem aux_sym_7738 (le : AuxNs4880) (ins : auxDef_8308) {s g Φ s' Φ' x'} (c : aux_sym_2857 m m' V p s g Φ) (c' : aux_sym_2857 m' m V p s' g⁻¹ Φ')
    (h' : aux_sym_9112 m' m V s' g⁻¹ x') (u' : m'.AuxNs417 V (aux_sym_6869 Φ w)) (z : ∃ i, w.valuation (T.ι (m.z i)) = 1) :
    (aux_sym_5128 V fun K π => ∀ y ∈ aux_sym_10258 T K (.range m.z ∪ aux_sym_5578 m' Φ), y ∈ w → ∃ a ∈ aux_sym_10258 T K (.range m.z), w.valuation (y - a) ≤ w.valuation (aux_decl_458 T π)) ∧
    (aux_sym_5128 V fun K π => AuxNs6552 (aux_sym_10258 T K (aux_sym_5578 m' Φ)) (aux_sym_10258 T K (aux_sym_5578 m' Φ ∪ .range m.z)) (p + 1) ∧ ∀ w, m'.AuxNs417 V (aux_sym_6869 Φ w) →
      AuxNs2621 (aux_sym_10258 T K (aux_sym_5578 m' Φ)) w (aux_decl_458 T π) ∧ ∀ y ∈ aux_sym_10258 T K (aux_sym_5578 m' Φ), y ∈ w → ∃ a b : m'.A V ⊤, b ∉ m'.aux_sym_251 V ⊤ ∧ y * T.ι (Φ b.1) = T.ι (Φ a.1)) ∧
    ∀ w', m'.AuxNs417 V (aux_sym_6869 Φ w') → (∃ i, w'.valuation (T.ι (m.z i)) = 1) → ∀ y ∈ aux_sym_10258 T ⊤ (.range m.z ∪ aux_sym_5578 m' Φ), y ∈ w → y ∈ w' := by
  obtain ⟨-, G, G', -⟩ := c.aux_sym_1573
  have p1 := G.1.one_lt
  obtain ⟨u, aux_sym_5026⟩ := (ins T m m' V p s g Φ c).2.1 w u' z
  refine ⟨?_, (and_iff_left_of_imp fun H w' v' z' y a => ?_).2 (aux_lem_12488 (le.2 T m' V p G' _ (comap_mem_lem_3 (m' := m) g⁻¹) (aux_sym_5578 m Φ.symm) (by
    rintro _ ⟨i, rfl⟩ γ q; exact aux_sym_10978 (aux_sym_9142 c.pb.1) q (m.aux_sym_961 i)) (Set.finite_range _)) fun K π ⟨d, q⟩ => ⟨?_, fun w u => ⟨?_, fun y a b => ?_⟩⟩)⟩
  · obtain ⟨w₂, v, z₂⟩ := (ins T m' m V p s' g⁻¹ Φ' c').2.2 x' h'
    let t : aux_sym_4014 := ⟨_, inv_mem (mul_mem c'.pb.2.1 c.pb.2.1)⟩
    have e : ∀ j, T.ι (Φ'.symm (m'.z j)) = aux_decl_458 T t * T.ι (Φ (m'.z j)) := fun j => (congrArg _ (aux_eq_lem_11073 fun x => by
      rw [map_mul, aux_sym_9142 c'.pb.1, c.pb.1, inv_inv, aux_sym_2165, aux_sym_2165, AlgHom.commutes, show algebraMap aux_sym_4014 ℂ t = (s'.1 * s.1)⁻¹ from rfl,
        Units.val_inv_eq_inv_val]
      field_simp)).trans (map_mul _ _ _)
    have t1 : w.valuation (aux_decl_458 T t) < 1 := (u.alg_hom_complex_iff_lem_2 t).2 (by
      have a := c.pb.2.2
      have b := c'.pb.2.2
      rw [map_mul, map_pow] at a b
      rw [show t.1 = (s'.1 * s.1)⁻¹ from rfl, map_inv₀, map_mul, mul_inv, inv_eq_of_mul_eq_one_right a, inv_eq_of_mul_eq_one_right b,
        ← pow_add]
      exact pow_lt_one₀ zero_le (aux_sym_10943 G) (by have := T.kpos; omega))
    refine aux_lem_12488 (aux_lem_5499 (aux_lem_5499 (aux_lem_5499 (aux_mem_lem_802 (T := T) t) aux_sym_5026) ((ins T m' m V p s' g⁻¹ Φ' c').2.1 w₂ v z₂).2) (le.2 T m V p G _ (comap_mem_lem_3 (m' := m') g)
      (aux_sym_5578 m' Φ) (by rintro _ ⟨i, rfl⟩ γ q; exact aux_sym_10978 c.pb.1 q (m'.aux_sym_961 i)) (Set.finite_range _)))
      fun K π ⟨⟨⟨aux_sym_10772, r1⟩, r2⟩, d, q⟩ y a b => by_contra fun n => ?_
    rw [← aux_eq_lem_6524 (Φ := Φ') (w := w₂)] at r2
    obtain ⟨-, aux_sym_1252, j, aux_sym_8663⟩ := of_comap_lem_3 (ex Φ'.symm) r2
    simp only [aux_lem_29527, Set.image_union, ← Set.range_comp, Function.comp_def, aux_eq_lem_15429, Φ'.symm_apply_apply] at aux_sym_1252 aux_sym_8663
    have aux_sym_5634 := v.int ((ins T m' m V p s' g⁻¹ Φ' c').1 j)
    have aux_sym_2846 : T.ι (Φ'.symm (m'.z j)) ∈ aux_sym_10258 T K (.range m.z ∪ aux_sym_5578 m' Φ) := e j ▸ mul_mem (aux_sym_10772 _) (aux_mem_lem_1122 (.inr ⟨j, rfl⟩))
    obtain ⟨x0, -, x1⟩ := aux_iff_lem_1376.1 ((aux_sym_4613 aux_sym_5634).antisymm (sub_zero (T.ι _) ▸ aux_sym_8663 0 (zero_mem _)))
    have l := c'.le
    rw [inv_inv, aux_sym_9982] at l
    have := aux_le_lem_5420 d (fun a b => ⟨fun k => aux_decl_353 v ((q w u).2 a b k), fun k => aux_decl_353 u ((q _ v).2 a b k)⟩)
      (fun k => (aux_sym_236.1 (e j ▸ small t1 (aux_iff_lem_1353.1 (u' (aux_sym_5491 m' V j)).1))).elim x0 fun n => n ((k _ (inv_mem aux_sym_2846)).2 x1))
      (aux_lem_17946 a b fun a' k => not_lt.1 fun l => n ⟨a', k, r1.1 _ (Set.union_comm _ _ ▸ sub_mem a (d.1 k)) l⟩)
      (of_prime_lem_85 G.1 (aux_decl_339 G v) aux_sym_2846 aux_sym_5634 (aux_sym_1252 _ (aux_mem_lem_1122 (.inr ⟨j, rfl⟩)) aux_sym_5634) aux_sym_8663)
    omega
  · obtain ⟨v, ra'⟩ := (ins T m m' V p s g Φ c).2.1 w' v' z'
    obtain ⟨K, π, ⟨⟨d, q⟩, ⟨-, r1, i, r2⟩, -, aux_sym_1252, j, aux_sym_8663⟩, aux_sym_5154⟩ := le.1 T V p _ G.1 (aux_sym_10943 G) (aux_lem_5499 H (aux_lem_5499 aux_sym_5026 ra')) 1 _ _
      fun _ => Set.union_comm _ _ ▸ a
    have aux_sym_4870 : ∀ {w w'}, m'.AuxNs417 V (aux_sym_6869 Φ w) → m'.AuxNs417 V (aux_sym_6869 Φ w') → ∀ a ∈ aux_sym_10258 T K (aux_sym_5578 m' Φ), a ∈ w → a ∈ w' := fun u v a b k =>
      ((q _ u).2 a b k).elim fun a₁ ⟨b₁, e⟩ => aux_lem_43 ((aux_sym_4613 (aux_iff_lem_1353.1 (v b₁).1)).eq_of_not_lt (mt (aux_iff_lem_1143.symm.trans (v b₁).2).1 e.1))
        (by rw [mul_comm, e.2]; exact aux_iff_lem_1353.1 (v a₁).1)
    have aux_sym_10856 := fun i => aux_mem_lem_1122 (K := K) (u := aux_sym_5578 m' Φ ∪ .range m.z) (.inr ⟨i, rfl⟩)
    refine (not_not.1 (fun n => ?_ : ¬ ¬ ∀ y ∈ aux_sym_10258 T K _, y ∈ w ↔ y ∈ w') y (aux_sym_5154 0)).1
    have := aux_le_lem_5420 d (fun a b => ⟨aux_sym_4870 u' v' a b, aux_sym_4870 v' u' a b⟩) n (of_prime_lem_85 G.1 (aux_decl_339 G u) (aux_sym_10856 i) (u (aux_sym_5491 m V i)).1 (r1 _ (aux_sym_10856 i) (u (aux_sym_5491 m V i)).1) r2)
      (of_prime_lem_85 G.1 (aux_decl_339 G v) (aux_sym_10856 j) (v (aux_sym_5491 m V j)).1 (aux_sym_1252 _ (aux_sym_10856 j) (v (aux_sym_5491 m V j)).1) aux_sym_8663)
    omega
  · simpa only [aux_lem_29527, Set.image_union, ← Set.range_comp, Function.comp_def, Φ.apply_symm_apply] using
      aux_lem_17285 (ex Φ) (aux_lem_31732 d c.le)
  · simpa only [aux_lem_29527, aux_eq_lem_12437, ← Set.range_comp, Function.comp_def] using of_comap_lem_9 (ex Φ) (q _ u).1
  · rw [aux_sym_5578, ← Function.comp_def, Set.range_comp, ← aux_lem_29527] at a
    obtain ⟨y, a, rfl⟩ := a
    exact ((q _ u).2 y a b).imp fun a₁ => .imp fun b₁ => .imp_right fun e => by rw [← aux_eq_lem_15429, ← aux_eq_lem_15429, ← e, map_mul]; rfl

theorem aux_decl_298 (aux_sym_8261 : aux_sym_2654) (le : AuxNs4880) (ins : auxDef_8308) (aux_sym_5923 : auxDef_9754) : aux_sym_7729 := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' s g Φ s' Φ' x x' c c' h h'
  obtain ⟨int, aux_sym_4725, aux_sym_5959⟩ := ins T m m' V p s g Φ c
  obtain ⟨w, u', z⟩ := aux_sym_5959 x h
  obtain ⟨u, aux_sym_5026⟩ := aux_sym_4725 w u' z
  obtain ⟨f1, f2, aux_sym_2616⟩ := aux_sym_7738 le ins c c' h' u' z
  let ρ : m.A V ⊤ →+* w := (T.ι.comp (m.A V ⊤).subtype).codRestrict w fun a => (u a).1
  let ρ' : m'.A V ⊤ →+* w := ((T.ι.comp (Φ : T.R →+* T.R)).comp (m'.A V ⊤).subtype).codRestrict w fun a => aux_iff_lem_1353.1 (u' a).1
  obtain ⟨e, he⟩ := aux_sym_4696 R ((residue w).comp ρ) fun a => (aux_iff_lem_1633 _).trans (u a).2
  obtain ⟨e', aux_sym_7719⟩ := aux_sym_4696 R' ((residue w).comp ρ') fun a => (aux_iff_lem_1633 _).trans (aux_iff_lem_1143.symm.trans (u' a).2)
  have cg : ∀ {y : w} {a : T.Ω} (l : w.valuation (y - a) < 1), ∃ a' : w, a'.1 = a ∧ residue w a' = residue w y := fun {y a} l =>
    ⟨y - ⟨_, aux_sym_5023 l⟩, by simp, by rw [map_sub, (aux_iff_lem_1633 ⟨_, aux_sym_5023 l⟩).2 l, sub_zero]⟩
  have aux_sym_9054 : ∀ {m : T.aux_sym_6412} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {ρ : m.A V ⊤ →+* w} {e : κ →+* ResidueField w}, aux_sym_6687 r →
      (∀ a, e (r a) = residue w (ρ a)) → (∀ y : w, (∃ a b, b ∉ m.aux_sym_251 V ⊤ ∧ y.1 * ρ b = ρ a) → ∃ b, e b = residue w y) ∧
      ∀ L : Subfield T.Ω, (∀ a, (ρ a).1 ∈ L) → ∀ b, ∃ y : w, y.1 ∈ L ∧ residue w y = e b := fun {m κ _ r ρ e} R he =>
    ⟨fun y ⟨a, b, n, q⟩ => ⟨r a / r b, by
      rw [map_div₀, div_eq_iff ((map_ne_zero e).2 (mt (R.1 b).1 n)), he, he, ← map_mul]; exact congrArg _ (Subtype.ext q.symm)⟩,
    fun L l b => by
      obtain ⟨a, a', n, q⟩ := aux_sym_4111 R b
      have n' := (map_ne_zero e).2 n
      obtain ⟨u0, -, u⟩ := aux_iff_lem_1376.1 ((aux_sym_4613 (ρ a').2).eq_of_not_lt (mt (aux_iff_lem_1633 _).2 (he a' ▸ n')))
      refine ⟨ρ a * ⟨_, u⟩, mul_mem (l a) (inv_mem (l a')), mul_right_cancel₀ n' ?_⟩
      rw [← map_mul, q, he, he, ← map_mul]
      exact congrArg _ (Subtype.ext (inv_mul_cancel_right₀ u0 _))⟩
  have h_step_15391 := mem_of_alg_hom_lem_45 Φ (m := m') (V := V) (u := .range m.z ∪ aux_sym_5578 m' Φ) fun i => .inr ⟨i, rfl⟩
  have h_step_48270 := mem_of_alg_hom_lem_45 .refl (V := V) (u := aux_sym_5578 m' Φ ∪ .range m.z) fun i => .inr ⟨i, rfl⟩
  choose φ₀ h₀ using fun b => show ∃ b₀, e b₀ = e' b by
    obtain ⟨y, a, q⟩ := (aux_sym_9054 R' aux_sym_7719).2 _ h_step_15391 b
    obtain ⟨K, π, ⟨k, -, l⟩, aux_sym_5154⟩ := le.1 T V p _ G.1 (aux_sym_10943 G) (aux_lem_5499 f1 (le.2 T m V p G _ m.op.1 ∅ (by simp) (by simp))) 1 _ _ fun _ => a
    obtain ⟨_, a1, a2⟩ := k y (aux_sym_5154 0) y.2
    obtain ⟨a, rfl, a3⟩ := cg (a2.trans_lt (l w u).1.2.2.1)
    exact q ▸ a3 ▸ (aux_sym_9054 R he).1 a ((l w u).2 a a1 a.2)
  let φ : κ' →+* κ := ⟨⟨⟨φ₀, e.injective (by simp [h₀])⟩, fun a b => e.injective (by simp [h₀])⟩, e.injective (by simp [h₀]),
    fun a b => e.injective (by simp [h₀])⟩
  replace h₀ : ∀ b, e (φ b) = e' b := h₀
  clear_value φ
  have aux_sym_734 : ∀ a' a b, φ (r' a') * r b = r a ↔ w.valuation (T.ι (Φ a'.1 * b.1 - a.1)) < 1 := fun a' a b => by
    rw [← e.injective.eq_iff, map_mul, h₀, he, he, aux_sym_7719, ← sub_eq_zero, map_sub, map_mul]
    have := aux_iff_lem_1633 (ρ' a' * ρ b - ρ a)
    rwa [map_sub, map_mul] at this
  have lv := fun (y : T.Ω) a => le.1 T V p _ G.1 (aux_sym_10943 G) (aux_lem_5499 f2 aux_sym_5026) 1 (fun _ => aux_sym_5578 m' Φ ∪ .range m.z) (fun _ => y) fun _ => a
  obtain ⟨i, hi⟩ : ∃ i, ∀ b, φ b ≠ r (aux_sym_5491 m V i) := by
    by_contra! H
    choose b hb using H
    choose y aux_sym_2778 y2 using fun i => (aux_sym_9054 R' aux_sym_7719).2 _ (mem_of_alg_hom_lem_45 Φ (u := aux_sym_5578 m' Φ) fun i => ⟨i, rfl⟩) (b i)
    obtain ⟨K, π, ⟨-, -, i, k⟩, aux_sym_5154⟩ := le.1 T V p _ G.1 (aux_sym_10943 G) aux_sym_5026 _ _ _ fun i => aux_sym_2778 ((Fintype.equivFin _).symm i)
    refine (k (y i) (by simpa using aux_sym_5154 (Fintype.equivFin _ i))).not_gt ((aux_iff_lem_1633 (ρ (aux_sym_5491 m V i) - y i)).1 ?_)
    rw [map_sub, y2, ← h₀, hb, he]
    exact sub_self _
  have cs : ∀ (c : aux_sym_4014) k, φ (r' ⟨_, m'.aux_sym_3826 (c := c) k⟩) = r ⟨_, m.aux_sym_3826 k⟩ := fun c k =>
    (mul_one _).symm.trans (map_one r ▸ (aux_sym_734 _ _ 1).2 (by simp))
  refine ⟨φ, c.pb.1, ⟨w, u, u', aux_sym_734⟩, ⟨fun j => ?_, ⟨le_top, fun k => r (aux_sym_5491 m V i) ^ k.1, fun b _ => ?_⟩, Set.Subset.antisymm ?_ ?_⟩,
    ⟨fun b => ?_, fun n => (n _).elim hi⟩, int, fun γ a γ' a' Ξ x I τ ξ ⟨k, ⟨c₀, hc, k₀⟩, t⟩ k' b' => ?_⟩
  · obtain ⟨N, d, d1, ⟨i, d2⟩, d3⟩ := sum_eq_zero_lem_2 G (y := Φ (m'.z j)) fun t x => by
      simp only [c.pb.1 _, T.aux_sym_1126, smul_comm s t]; exact m'.aux_sym_7014 j t _
    refine of_finset_sum_lem_16 R G d d1 ⟨i, d2.1, mt (R.1 _).1 d2.2⟩ (e.injective ?_)
    simp only [map_sum, map_mul, map_pow, h₀, he, aux_sym_7719, RingHom.comp_apply, map_zero]
    simp only [← map_pow, ← map_mul, ← map_sum]
    exact (congrArg _ (Subtype.ext ((map_sum w.subtype _ _).trans (.trans (sum_congr rfl fun _ _ => by
      simp only [map_mul, map_pow]; rfl) ((map_sum T.ι _ _).symm.trans ((congrArg T.ι d3).trans (map_zero _))))))).trans (map_zero _)
  · obtain ⟨y, a, q⟩ := (aux_sym_9054 R he).2 _ h_step_48270 b
    obtain ⟨K, π, ⟨⟨d, l⟩, -, k, -⟩, aux_sym_5154⟩ := lv y a
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero G.1.ne_zero
    have aux_sym_10856 := aux_mem_lem_1122 (K := K) (u := aux_sym_5578 m' Φ ∪ .range m.z) (.inr ⟨i, rfl⟩)
    obtain ⟨a, a1, a2⟩ := k _ aux_sym_10856 (ρ (aux_sym_5491 m V i)).2
    obtain ⟨d, d1, d2⟩ := ((le_of_prime_lem_19 G.1 d (l w u').1 (aux_decl_339 G u) ⟨aux_sym_10856, (ρ (aux_sym_5491 m V i)).2⟩ a1 a2 fun a a1 => not_lt.1 fun n => by
      obtain ⟨a, rfl, a3⟩ := cg (y := ρ (aux_sym_5491 m V i)) n
      obtain ⟨b, q⟩ := (aux_sym_9054 R' aux_sym_7719).1 a ((l w u').2 a a1 a.2)
      exact hi b (e.injective (by rw [h₀, q, a3, he]; rfl))).2 y (aux_sym_5154 0) y.2).2
    choose t ht using fun k => (aux_sym_9054 R' aux_sym_7719).1 ⟨_, (d1 k).2⟩ ((l w u').2 _ (d1 k).1 (d1 k).2)
    obtain ⟨a, a3, aux_sym_6438⟩ := cg d2
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun k => ⟨φ (t k), _, rfl⟩, e.injective ?_⟩
    simp only [Subfield.smul_def, smul_eq_mul, map_sum, map_mul, map_pow, h₀, ht, he, ← q, ← aux_sym_6438, RingHom.comp_apply]
    simp only [← map_pow (residue w), ← map_mul, ← map_sum]
    exact congrArg _ (Subtype.ext ((map_sum w.subtype _ _).trans (by rw [a3, aux_sym_10448, sum_range]; rfl)))
  · rintro _ ⟨_, ⟨⟨_, _⟩, ⟨c, k, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨c, k, rfl⟩, (cs c k.1).symm⟩
  · rintro _ ⟨⟨_, _⟩, ⟨c, k, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨c, k, rfl⟩, rfl⟩, cs c k.1⟩
  · obtain ⟨y, a, q⟩ := (aux_sym_9054 R he).2 _ h_step_48270 b
    obtain ⟨K, π, ⟨⟨-, l⟩, -, k, -⟩, aux_sym_5154⟩ := lv y a
    obtain ⟨_, a1, a2⟩ := k _ (aux_sym_5154 0) y.2
    obtain ⟨a, rfl, a3⟩ := cg (y := y ^ p) a2
    exact ((aux_sym_9054 R' aux_sym_7719).1 a ((l w u').2 a a1 a.2)).imp fun b' q' => e.injective (by rw [h₀, q', a3, map_pow, map_pow, q])
  have fx : ∀ f : m.A V ⊤, T.ρ γ⁻¹ f = f := fun f => m.aux_mem_lem_2490 f.2 _ (inv_mem a)
  have ev : ∀ f, T.ev (γ • x) f = T.ev x (T.ρ γ⁻¹ f) := fun f => by rw [aux_eq_lem_303, inv_inv]
  have e1 : Ξ b' = T.ρ γ⁻¹ (Φ b') := aux_eq_lem_11073 fun x => by
    rw [ξ, aux_eq_lem_303, c.pb.1, inv_inv, ← T.aux_sym_2867 γ' _ (s • g • γ • x), m'.aux_mem_lem_2490 b'.2 _ a', T.aux_sym_1126, mul_smul, mul_smul]
  have key : ∀ f, T.ι f ∈ aux_sym_10258 T ⊤ (.range m.z ∪ aux_sym_5578 m' Φ) → T.ι f ∈ w → aux_sym_4592 V (τ (T.ρ γ⁻¹ f)) := fun f b₁ b₂ =>
    aux_sym_5923 T m m' V p s g Φ c int f b₁ (fun w' v' z' => ⟨(aux_sym_4725 w' v' z').1, aux_sym_2616 w' v' z' _ b₁ b₂, (aux_sym_7738 le ins c c' h' v' z').1⟩) (γ • x) I
      (τ.comp (T.ρ γ⁻¹)) ⟨k.smul a, ⟨c₀, hc, by rwa [ev, fx ⟨_, aux_mem_lem_1971 G c₀ I⟩]⟩, fun f => (t.1 _).trans (ev f).symm, fun b =>
        (congrArg τ (fx (aux_sym_5491 m V _))).trans ((t.2 b).trans (by rw [ev, show T.ρ γ⁻¹ (m.z (I b)) = m.z (I b) from fx (aux_sym_5491 m V _)]))⟩
      (by simpa [T.aux_sym_1126, mul_smul] using k'.smul (inv_mem a'))
  refine ⟨e1 ▸ key _ (h_step_15391 b') (ρ' b').2, fun a b q => ?_⟩
  rw [e1, ← fx a, ← fx b, ← map_mul, ← map_sub]
  have L1 : T.ι (Φ b' * b - a) ∈ aux_sym_10258 T ⊤ (.range m.z ∪ aux_sym_5578 m' Φ) := by
    rw [map_sub, map_mul]
    exact sub_mem (mul_mem (h_step_15391 b') (Set.union_comm _ _ ▸ h_step_48270 b)) (Set.union_comm _ _ ▸ h_step_48270 a)
  rw [aux_sym_734] at q
  generalize Φ b' * b - a = F at q L1
  obtain ⟨t, ht⟩ := (aux_sym_8261 T m V p G).2.2 w u (T.ι F)
  obtain rfl | t0 := eq_or_ne t 0
  · obtain rfl : F = 0 := by simpa [aux_sym_6931] using ht
    exact fun μ => by simp
  have e2 : T.ι (algebraMap aux_sym_4014 T.R t⁻¹ * F) = T.ι F / aux_decl_458 T t := by rw [map_mul, ← RingHom.comp_apply, map_inv₀, div_eq_inv_mul]; rfl
  have := key _ (by
    rw [map_mul]; exact mul_mem (Subfield.subset_closure ⟨_, .inl ⟨_, ⟨trivial, trivial⟩, rfl⟩, rfl⟩) L1) (e2 ▸ aux_sym_3308 ht.le)
  rw [← Algebra.smul_def, map_smul, map_smul] at this
  intro μ
  simpa [Algebra.smul_def, alg_hom_complex_eq_lem, t0] using small ((u.alg_hom_complex_iff_lem_2 t).1 (ht ▸ q)) (this μ)

end aux_sym_6671.AuxNs64.P
