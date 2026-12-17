import Proofs.General.AuxDefs2
import Proofs.IntermediateField.IntermediateFieldValuationDerivation7

noncomputable section

open Matrix IntermediateField Set aux_sym_9017 AuxNs5267.aux_sym_2504.J

namespace aux_sym_7646.K

open aux_sym_6404 in
theorem aux_lem_8634 : AuxStruct310 → AuxStruct20 → auxDef_14225 → algHomExpDef_2 → Germ → auxDef_10151 := by
  intro o aux_sym_1979 aux_sym_8374 aux_sym_1524 aux_sym_7426 k E _ _ _ _ n q z D y μ a aux_sym_1032 l x al
  obtain ⟨𝒜, h1, h2, h3, h4⟩ := aux_sym_1979 k E n q z D y μ a aux_sym_1032
  choose u i hd using fun p : 𝒜 => h1 p.1 p.2
  have aux_sym_4494 : ∀ {S : ValuationSubring E → Prop}, {O ∈ 𝒜 | S O}.Finite → {p : 𝒜 | S p.1}.Finite := fun h =>
    (h.preimage Subtype.val_injective.injOn).subset fun p hp => ⟨p.2, hp⟩
  have hf : ∀ f, {p : 𝒜 | f ∉ p.1}.Finite := fun f => aux_sym_4494 (h2 f)
  have fa : ∀ {m : ℕ} (y : Fin m → E), {p : 𝒜 | ¬ ∀ j, y j ∈ p.1}.Finite := fun y =>
    (finite_iUnion fun j => hf (y j)).subset fun p hp => by simpa using hp
  obtain ⟨ord, t, Γ, H, K, ho, ht', hΓ, hH, hK, H0, un, aux_sym_8675⟩ := aux_decl_135 o.aux_sym_7649 o.aux_sym_1466 o.aux_sym_9394 o.aux_sym_5807 a (fun p : 𝒜 => p.1) u i hd hf (aux_sym_4494 h3)
    (fun p => μ p.1) ((fa y).subset fun p hp hn => hp (aux_sym_1032.2.1 _ hn)) x al
  rcases aux_sym_8374 𝒜 Γ H K H0 un with ⟨N, aux_sym_3759, γ, m, le⟩ | ⟨w, aux_sym_6643, h_step_35949, aux_sym_7367, wK⟩
  · obtain ⟨g, aux_sym_6713, hg⟩ := aux_sym_8675 N γ m le
    exact .inl ⟨N, aux_sym_3759, g, aux_sym_6713, aux_sym_7269 fun j => h4 N _ fun O hO π hπ => hg j ⟨O, hO⟩ π hπ⟩
  refine .inr ?_
  have aux_sym_3308 := fun p : 𝒜 => o.aux_sym_1466 k E a.fg _ p.1 (u p) (i p) (hd p).1
  choose v aux_sym_2268 hπ aux_sym_6589 using fun p : {p : 𝒜 // 0 < w p} =>
    aux_sym_1524 E (AlgebraicClosure E) p.1.1 (u p.1 (i p.1)) (w p.1) (aux_sym_3308 p.1).1.1 (hd p.1).2 p.2
  choose F ξ hg using fun p : {p : 𝒜 // 0 < w p} =>
    aux_sym_7426 k E (AlgebraicClosure E) n (μ p.1.1) p.1.1 (u p.1) (i p.1) (v p) a.fg (hd p.1).1 (hd p.1).2 (aux_sym_2268 p) (aux_sym_6589 p)
  have aux_sym_4613 : ∀ p, ∀ b ∈ p.1.1, v p (algebraMap E (AlgebraicClosure E) b) ≤ 1 := fun p b hb => by
    have := (aux_sym_6589 p b 1).2 (by rw [map_one]; exact (p.1.1.valuation_le_one_iff _).2 hb)
    rwa [map_one, map_one] at this
  have h_step_45513 : ∀ {S : 𝒜 → Prop}, {p | S p}.Finite → {p : {p : 𝒜 // 0 < w p} | S p.1}.Finite := fun h =>
    h.preimage Subtype.val_injective.injOn
  let A : RingHomLogSumStruct E (AlgebraicClosure E) :=
    { P := {p : 𝒜 // 0 < w p}
      e := fun _ => algebraMap E _
      v := v
      aux_sym_2268 := aux_sym_2268
      nat := fun p c c0 => by
        have h_step_5013 : (c : k) ≠ 0 := Nat.cast_ne_zero.2 c0
        have e : p.1.1.valuation (algebraMap k E c) = p.1.1.valuation 1 := by
          rw [map_one]
          exact aux_lem_319 ((map_ne_zero _).2 h_step_5013) ((aux_sym_3308 p.1).1.2 _) (by rw [← map_inv₀]; exact (aux_sym_3308 p.1).1.2 _)
        have := le_antisymm ((aux_sym_6589 p _ _).2 e.le) ((aux_sym_6589 p _ _).2 e.ge)
        rwa [map_natCast, map_natCast, map_one, map_one] at this
      fin := fun b => (h_step_45513 (hf b)).subset fun p hp hb => absurd (aux_sym_4613 p b hb) (not_le.2 hp)
      prod := fun b aux_sym_3389 => by
        obtain ⟨γ, m, hγ⟩ := hΓ b aux_sym_3389
        have e : ∀ p : {p : 𝒜 // 0 < w p}, Real.log (v p (algebraMap E (AlgebraicClosure E) b)) = -(w p.1 * γ p.1) := fun p => by
          rw [(ho p.1).aux_decl_95 (hπ p) (aux_sym_6589 p) aux_sym_3389, hγ, Rat.cast_intCast]
        rw [finsum_congr e, finsum_neg_distrib, aux_sym_5526 w aux_sym_6643, h_step_35949 γ m, neg_zero] }
  let X : AuxNs157 k (AlgebraicClosure E) n μ := ⟨A, fun p => p.1.1, F, ξ, fun _ => rfl, hg⟩
  have dl : ∀ p : {p : 𝒜 // 0 < w p}, (X.co z p).det ≠ 0 ∧ Real.log (v p (X.co z p).det) = -(w p.1 * K p.1) := fun p => by
    obtain ⟨u', i', D', s, d', h', a', hA, -, hs⟩ := (hg p).frame
    have := det_lem_36 o.aux_sym_7649 o.aux_sym_1466 o.aux_sym_9394 a (hd p.1).1 (ho p.1) (hπ p) (aux_sym_6589 p) d' h' a' (A := X.co z p) (fun j b => hA j (z b)) hs
    refine ⟨this.1, this.2.trans ?_⟩
    rw [hK]; push_cast; rfl
  refine ⟨X, ⟨fun p => (dl p).1, (h_step_45513 ((fa z).union K.support.finite_toSet)).subset fun p hp => ?_⟩, ?_, ?_⟩
  · by_contra hn
    have n1 : ∀ j, z j ∈ p.1.1 := not_not.1 fun h => hn (.inl h)
    have aux_sym_6544 : K p.1 = 0 := Finsupp.notMem_support_iff.1 fun h => hn (.inr h)
    refine hp ⟨fun j b => ((hg p).keep j _ ((hg p).sub (z b))).2 (aux_sym_4613 p _ (n1 b)), ?_⟩
    have e := (dl p).2
    rw [aux_sym_6544, Rat.cast_zero, mul_zero, neg_zero] at e
    exact Real.eq_one_of_pos_of_log_eq_zero ((v p).pos (dl p).1) e
  · have e : ∀ p : {p : 𝒜 // 0 < w p}, Real.log (⨆ j, v p (algebraMap E (AlgebraicClosure E) (aux_sym_4033.aux_sym_62 x j))) = w p.1 * H p.1 :=
      fun p => by
        rw [alg_hom_i_sup_eq_lem_2 (ht' p.1) (aux_sym_6589 p), (ho p.1).aux_decl_95 (hπ p) (aux_sym_6589 p) (aux_ne_zero_lem_1078 (ht' p.1)), hH]
        push_cast; ring
    exact (finsum_congr e).trans ((aux_sym_5526 w aux_sym_6643 H).trans aux_sym_7367)
  · have e : ∀ p : {p : 𝒜 // 0 < w p}, Real.log (aux_sym_2804 (v p) (X.co z p * (1 : Matrix (Fin n) (Fin n) E).map
        (algebraMap E (AlgebraicClosure E)))) = -(w p.1 * K p.1) := fun p => by
      rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one,
        ((o.loc _ (Fin n) (Fin n) Unit (v p) (aux_sym_2268 p)).1 1 (X.co z p) 1).2.2.2 id (fun j hj => absurd ⟨j, rfl⟩ hj), submatrix_id_id]
      exact (dl p).2
    refine le_trans (le_of_eq ?_) wK
    refine (congrArg Neg.neg (finsum_congr e)).trans ?_
    rw [finsum_neg_distrib, neg_neg, aux_sym_5526 w aux_sym_6643]

end aux_sym_7646.K
