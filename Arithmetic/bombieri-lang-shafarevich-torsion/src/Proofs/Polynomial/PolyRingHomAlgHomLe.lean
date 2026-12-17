import Proofs.Polynomial.PolyRingHomAlgHomExists
import Proofs.Computability.RingHomAlgHomPrimeLe

namespace aux_sym_9224.AuxNs6566

open aux_sym_7783 Filter Polynomial

theorem aux_lem_22614 : ∃ (g : ℕ → ℤ[X]) (d : ℕ → ℕ), Function.Surjective g ∧ Computable d ∧
    (Computable fun x : ℕ × ℕ => (g x.1).coeff x.2) ∧ ∀ n, (g n).natDegree ≤ d n := by
  obtain ⟨f, hf, hf'⟩ : ∃ f : ℕ → List ℤ, Computable f ∧ ∀ q, f (Encodable.encode q) = q :=
    ⟨fun n => (Encodable.decode n).getD default,
      Computable.option_getD Computable.decode (Computable.const _), by simp⟩
  have hc : ∀ (l : List ℤ) i,
      (∑ i ∈ Finset.range l.length, monomial i (l.getD i 0)).coeff i = l.getD i 0 := by
    intro l i
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [List.getD_eq_default _ _ (not_lt.1 h)]
  refine ⟨fun n => ∑ i ∈ Finset.range (f n).length, monomial i ((f n).getD i 0),
    fun n => (f n).length, fun P => ⟨Encodable.encode ((List.range (P.natDegree + 1)).map P.coeff), ?_⟩,
    by fun_prop, by simp only [hc]; fun_prop, fun n => natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_⟩
  · ext i
    rw [hc, hf']
    by_cases h : i < P.natDegree + 1
    · simp [h]
    · rw [List.getD_eq_default _ _ (by simpa using h), coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [hc, List.getD_eq_default _ _ hi.le]

section
variable {Ω : Type} [Field Ω] (g : ℕ → ℤ[X]) (d : ℕ → ℕ)

def aux_sym_9152 (n : ℕ) : Set Ω := {z | z = 0 ∨ g n ≠ 0 ∧ ((g n).map (Int.castRingHom Ω)).IsRoot z}

def AuxNs281 (n : ℕ) (v : ℕ → Ω) : Prop := ∀ z, (∃ i < d n + 1, z = v (Nat.pair n i)) ↔ z ∈ aux_sym_9152 g n

def aux_sym_9982 (k : ℕ) : ℕ := Nat.pair k.unpair.1 (min k.unpair.2 (d k.unpair.1))

def aux_sym_9422 (q : Fin 4 → ℕ) (v : ℕ → Ω) : Prop :=
  v (aux_sym_9982 d (q 0)) * v (aux_sym_9982 d (q 1)) + v (aux_sym_9982 d (q 2)) = v (aux_sym_9982 d (q 3))

variable {g d}

theorem AuxNs281.congr {n : ℕ} {v w : ℕ → Ω} (h : AuxNs281 g d n v)
    (e : ∀ i < d n + 1, v (Nat.pair n i) = w (Nat.pair n i)) : AuxNs281 g d n w := fun z =>
  (exists_congr fun i => and_congr_right fun hi => by rw [e i hi]).trans (h z)

theorem AuxNs281.aux_sym_208 {k : ℕ} {v : ℕ → Ω} (h : AuxNs281 g d k.unpair.1 v) :
    v (aux_sym_9982 d k) ∈ aux_sym_9152 g k.unpair.1 := (h _).1 ⟨_, by omega, rfl⟩

theorem aux_eq_lem_10692 {n i : ℕ} (h : i < d n + 1) : aux_sym_9982 d (Nat.pair n i) = Nat.pair n i := by
  rw [aux_sym_9982, Nat.unpair_pair, min_eq_left (Nat.le_of_lt_succ h)]

variable [CharZero Ω]

theorem aux_lem_31066 (hd : ∀ n, (g n).natDegree ≤ d n) : ∃ v : ℕ → Ω, ∀ n, AuxNs281 g d n v := by
  refine ⟨fun k => ((g k.unpair.1).map (Int.castRingHom Ω)).roots.toList.getD k.unpair.2 0,
    fun n z => ?_⟩
  have h1 : ((g n).map (Int.castRingHom Ω)).roots.toList.length ≤ d n := by
    rw [Multiset.length_toList]
    exact (card_roots' _).trans (natDegree_map_le.trans (hd n))
  have h2 : z ∈ aux_sym_9152 g n ↔ z = 0 ∨ z ∈ ((g n).map (Int.castRingHom Ω)).roots.toList := by
    rw [Multiset.mem_toList, mem_roots',
      Polynomial.map_ne_zero_iff (Int.castRingHom Ω).injective_int]
    rfl
  simp only [Nat.unpair_pair, h2]
  generalize ((g n).map (Int.castRingHom Ω)).roots.toList = l at h1
  constructor
  · rintro ⟨i, -, rfl⟩
    by_cases h : i < l.length
    · right; simp [h]
    · exact Or.inl (List.getD_eq_default _ _ (not_lt.1 h))
  · rintro (rfl | h)
    · exact ⟨d n, by omega, (List.getD_eq_default _ _ h1).symm⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
      exact ⟨i, by omega, by simp [hi]⟩

omit [CharZero Ω] in
theorem frequently_filter_iff_lem (x : ℕ → {v : ℕ → Ω // ∀ n, AuxNs281 g d n v}) :
    ∃ y : {v : ℕ → Ω // ∀ n, AuxNs281 g d n v}, ∀ q, ∃ᶠ n in atTop, (aux_sym_9422 d q (x n).1 ↔ aux_sym_9422 d q y.1) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have : ∀ k, ∃ c, ∀ᶠ m in U, (x m).1 (aux_sym_9982 d k) = c := by
    intro k
    have hf : (aux_sym_9152 g k.unpair.1 : Set Ω).Finite :=
      (Set.finite_range fun i : Fin (d k.unpair.1 + 1) => (x 0).1 (Nat.pair k.unpair.1 i)).subset
        fun z hz => by
          obtain ⟨i, hi, rfl⟩ := ((x 0).2 _ z).2 hz
          exact ⟨⟨i, hi⟩, rfl⟩
    obtain ⟨c, -, hc⟩ := (Ultrafilter.eventually_exists_mem_iff (f := U)
      (P := fun c m => (x m).1 (aux_sym_9982 d k) = c) hf).1
      (Eventually.of_forall fun m => ⟨_, ((x m).2 _).aux_sym_208, rfl⟩)
    exact ⟨c, hc⟩
  choose y hy using this
  have hy' : ∀ k, ∀ᶠ m in U, (x m).1 (aux_sym_9982 d k) = y (aux_sym_9982 d k) := fun k => by
    have := hy (aux_sym_9982 d k)
    rwa [show aux_sym_9982 d (aux_sym_9982 d k) = aux_sym_9982 d k from aux_eq_lem_10692 (by omega)] at this
  refine ⟨⟨y, fun n => ?_⟩, fun q => Frequently.filter_mono (Eventually.frequently ?_)
    (Ultrafilter.of_le atTop)⟩
  · obtain ⟨m, hm⟩ := (eventually_all.2 fun i : Fin (d n + 1) => hy (Nat.pair n i)).exists
    exact ((x m).2 n).congr fun i hi => by rw [← hm ⟨i, hi⟩, aux_eq_lem_10692 hi]
  · filter_upwards [eventually_all.2 fun j => hy' (q j)] with m hm
    simp only [aux_sym_9422, hm]

end

theorem of_poly_computable_lem {g : ℕ → ℤ[X]} {d : ℕ → ℕ} (h1 : Computable d)
    (h2 : Computable fun x : ℕ × ℕ => (g x.1).coeff x.2) (hd : ∀ n, (g n).natDegree ≤ d n) :
    AuxNs344 fun n _ _ v => AuxNs281 g d n v := by
  have a0 : ComputablePred fun n => g n ≠ 0 :=
    (mem_of_computable_list_lem (r := fun n i => (g n).coeff i = 0) (aux_eq_lem_7371 h2 (const 0))
      (l := fun n => List.range (d n + 1)) (by fun_prop)).not.of_eq fun n => not_congr
      ⟨fun h => Polynomial.ext fun i => by
        by_cases hi : i < d n + 1
        · exact h i (List.mem_range.2 hi)
        · exact coeff_eq_zero_of_natDegree_lt (by have := hd n; omega), fun h => by simp [h]⟩
  have a1 := ((AuxNs2075.aux_sym_353 (A := ℕ × ℕ) (const 0)).eq (AuxNs2075.aux_sym_353 (i := fun x => 1 + Nat.pair x.1 x.2)
    (by fun_prop))).lt_of_computable_lem_6 (n := fun n => d n + 1) (by fun_prop)
  have a2 := (AuxNs2075.finset_sum_mem_of_computable_lem ((AuxNs2075.int h2).mul ((AuxNs2075.aux_sym_353 (const 0)).pow Computable.snd))
    (n := fun n => d n + 1) (by fun_prop)).eq AuxNs2075.aux_sym_256
  refine ((a1.iff (((AuxNs2075.aux_sym_353 (const 0)).eq AuxNs2075.aux_sym_256).aux_lem_284 ((AuxNs344.const a0).aux_decl_400 a2))).list_eq_of_computable_lem_3
    (const 1)).aux_lem_20008 fun n p _ v => ?_
  have e : ∀ z : PadicAlgCl p, ((g n).map (Int.castRingHom _)).IsRoot z ↔
      ∑ i ∈ Finset.range (d n + 1), ((g n).coeff i : PadicAlgCl p) * z ^ i = 0 := fun z => by
    rw [IsRoot, eval_map, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (hd n))]
    rfl
  simp only [AuxNs281, aux_sym_9152, Set.mem_ofPred_eq, e]
  constructor
  · intro h z
    have := h [z] rfl
    simp only [aux_eq_lem_5425 (w := [z]) (n := 1) rfl] at this
    exact this
  · intro h w hw
    simpa only [aux_eq_lem_5425 hw] using h (aux_sym_387 w v 0)

theorem aux_exists_lem_554 (h : primeDef_19) : ∃ _ : Primcodable aux_sym_4014, ComputableClass := by
  classical
  obtain ⟨g, d, hg, h1, h2, hd⟩ := aux_lem_22614
  have hix : Computable (aux_sym_9982 d) := by unfold aux_sym_9982; fun_prop
  have aux_sym_6589 : ∀ j, AuxNs2075 fun (x : List ((Fin 4 → ℕ) × Bool) × (Fin 4 → ℕ) × Bool) _ _ v =>
      v (aux_sym_9982 d (x.2.1 j)) := fun j => AuxNs2075.aux_sym_353 (by fun_prop)
  have hb : ∀ j, AuxNs344 fun (x : List ((Fin 4 → ℕ) × Bool) × (Fin 4 → ℕ) × Bool) _ _ v =>
      AuxNs281 g d (x.2.1 j).unpair.1 v := fun j => (of_poly_computable_lem h1 h2 hd).index (by fun_prop)
  have h3 := aux_lem_8759 h (((AuxNs344.aux_lem_30518 hb).aux_decl_400 (((((aux_sym_6589 0).mul (aux_sym_6589 1)).add (aux_sym_6589 2)).eq (aux_sym_6589 3)).iff
    (AuxNs344.const (aux_eq_lem_7371 (snd Computable.snd) (const true))))).mem_of_computable_list_lem_5 id')
  obtain ⟨x, hx⟩ := aux_lem_24378 (A := ℕ) (G := fun p => Fact p.Prime)
    (X := fun p _ => {v : ℕ → PadicAlgCl p // ∀ n, AuxNs281 g d n v}) (fun p _ q v => aux_sym_9422 d q v.1)
    (fun p _ => nonempty_subtype.2 (aux_lem_31066 hd))
    (h3.of_eq fun z => exists_congr fun hp => ⟨fun ⟨v, aux_sym_6589⟩ => by
      obtain ⟨u, hu⟩ := aux_lem_31066 (Ω := PadicAlgCl z.1) hd
      refine ⟨⟨fun k => if AuxNs281 g d k.unpair.1 v then v k else u k, fun n => ?_⟩, fun q hq => ?_⟩
      · by_cases hn : AuxNs281 g d n v
        · exact hn.congr fun i _ => by simp [hn]
        · exact (hu n).congr fun i _ => by simp [hn]
      · have aux_sym_5336 : ∀ j, AuxNs281 g d (aux_sym_9982 d (q.1 j)).unpair.1 v := fun j => by
          rw [aux_sym_9982, Nat.unpair_pair]; exact (aux_sym_6589 q hq).1 j
        simp only [aux_sym_9422, aux_sym_5336, if_true]
        exact (aux_sym_6589 q hq).2,
      fun ⟨v, aux_sym_6589⟩ => ⟨v.1, fun q hq => ⟨fun j => v.2 _, aux_sym_6589 q hq⟩⟩⟩)
    fun p _ => frequently_filter_iff_lem
  obtain ⟨v, aux_sym_6589, h4⟩ : ∃ v : ℕ → PadicAlgCl 2, (∀ n, AuxNs281 g d n v) ∧
      ComputablePred fun q => aux_sym_9422 d q v :=
    ⟨_, (x 2 inferInstance).2, (aux_lem_18339 hx (g := fun q => (2, q)) (by fun_prop)).of_eq fun q =>
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩⟩
  have hm : ∀ P : ℤ[X], P.map (Int.castRingHom (PadicAlgCl 2)) =
      (P.map (Int.castRingHom aux_sym_4014)).map (aux_sym_240 2) := fun P => by
    rw [Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _)]
  have : ∀ k, ∃ z, aux_sym_240 2 z = v (aux_sym_9982 d k) := by
    intro k
    rcases (aux_sym_6589 k.unpair.1).aux_sym_208 with h5 | ⟨h5, aux_sym_10106⟩
    · exact ⟨0, by rw [h5, map_zero]⟩
    · rw [hm] at aux_sym_10106
      exact (IsAlgClosed.splits _).mem_range_of_isRoot
        ((Polynomial.map_ne_zero_iff (Int.castRingHom aux_sym_4014).injective_int).2 h5) aux_sym_10106
  choose ν hν using this
  refine aux_exists_lem_283 (ν := ν) (fun z => ?_) (h4.of_eq fun q => ?_)
  · obtain ⟨P, aux_sym_6713, hP⟩ : IsAlgebraic ℤ z :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ aux_sym_4014).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
    obtain ⟨n, rfl⟩ := hg P
    rw [aeval_def, RingHom.ext_int (algebraMap ℤ aux_sym_4014) (Int.castRingHom aux_sym_4014), ← eval_map] at hP
    obtain ⟨i, hi, h5⟩ := (aux_sym_6589 n (aux_sym_240 2 z)).2 (Or.inr ⟨aux_sym_6713, by rw [hm]; exact IsRoot.map hP⟩)
    exact ⟨Nat.pair n i, (aux_sym_240 2).injective (by rw [hν, aux_eq_lem_10692 hi, h5])⟩
  · simp only [aux_sym_9422, ← hν, ← map_mul, ← map_add, (aux_sym_240 2).injective.eq_iff]

end aux_sym_9224.AuxNs6566

namespace aux_sym_9224

theorem aux_exists_lem_554 (h : primeDef_19) : ∃ _ : Primcodable aux_sym_4014, aux_sym_7783.ComputableClass :=
  AuxNs6566.aux_exists_lem_554 h

end aux_sym_9224
