import Proofs.Galois.GaloisNumberFieldValuationIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs465
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module
open scoped Classical
variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Algebra L K] [IsGalois L K] {R : Set (aux_sym_360 L)} {l : ℕ}

theorem aux_sym_9351 {M : Type} [AddGroup M] {H : AddSubgroup M} {a b : M} (e : a = b) (m : b ∈ H) : a ∈ H := e ▸ m
variable (L) in
def aux_sym_2504 (w : aux_sym_360 K) : Prop := ∀ g : Gal(K/L), aux_sym_4713 g w = w → g = 1
theorem aux_sym_4293 {w v : aux_sym_360 K} (h : aux_sym_2504 L v) (e : aux_sym_9054 L w = aux_sym_9054 L v) : (∑ g : Gal(K/L), if aux_sym_4713 g w = v then (1 : ℤ) else 0) = 1 := by
  obtain ⟨g, rfl⟩ := aux_sym_10015 e.symm
  refine (Finset.sum_eq_single g⁻¹ (fun a _ n => if_neg fun z => n (eq_inv_of_mul_eq_one_right (h (g * a) z))) (by simp)).trans (if_pos ?_)
  exact congrArg (aux_sym_4713 · v) (mul_inv_cancel g)
theorem aux_sym_2504.aux_sym_783 {w : aux_sym_360 K} (h : aux_sym_2504 L w) : aux_sym_8272 (algebraMap L K) w := (aux_sym_347 (L := L) w).elim fun _ e => AuxNs465.aux_sym_783 ((e w rfl).trans (aux_sym_4293 h rfl))
omit [NumberField L] [NumberField K] [IsGalois L K] in
theorem all [FiniteDimensional L K] {σ : Gal(K/L)} (s : ∀ g, g ∈ Subgroup.zpowers σ) {P : Gal(K/L) → Prop} (a : P 1)
    (b : ∀ g, P g → P (σ * g)) (g : Gal(K/L)) : P g := by
  obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 (s g)
  induction n with
  | zero => exact a
  | succ n ih => exact (congrArg P (pow_succ' σ n)).mpr (b _ ih)

def aux_decl_241 (R S : Set (aux_sym_360 L)) (Y T : AddSubgroup (aux_sym_1905 L)) : AddSubgroup (aux_sym_4569 L) where
  carrier := {d | ∃ z ∈ Y, ∃ x ∈ T, ∀ v ∉ R, d v = aux_sym_61 v z + if v ∈ S then 0 else aux_sym_61 v x}
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  add_mem' := fun ⟨z, a, x, b, e⟩ ⟨z', a', x', b', e'⟩ => ⟨z + z', add_mem a a', x + x', add_mem b b', fun v m => by
    rw [Finsupp.add_apply, e v m, e' v m, map_add, map_add]; split_ifs <;> ring⟩
  neg_mem' := fun ⟨z, a, x, b, e⟩ => ⟨-z, neg_mem a, -x, neg_mem b, fun v m => by
    rw [Finsupp.neg_apply, e v m, map_neg, map_neg]; split_ifs <;> ring⟩

theorem aux_sym_4494 [IsTotallyComplex L] (p : l.Prime) (d : finrank L K = l) (f : R.Finite) (r : ∀ w : aux_sym_360 K, aux_sym_9054 L w ∉ R → aux_sym_8272 (algebraMap L K) w) :
    ∃ (k : ℕ) (H : AddSubgroup (aux_sym_4569 L)), (∀ z ∈ V R k, aux_sym_3308 z ∈ H) ∧ (∀ v, l • .single v 1 ∈ H) ∧ (∀ v ∈ R, .single v 1 ∈ H) ∧
      (∀ w : aux_sym_360 K, aux_sym_2504 L w → .single (aux_sym_9054 L w) 1 ∈ H) ∧ ∃ v, .single v 1 ∉ H := by
  have := Fact.mk p
  have c := (IsGalois.card_aut_eq_finrank L K).trans d
  have aux_sym_1371 := isCyclic_of_prime_card c
  obtain ⟨σ, s⟩ := aux_sym_1371.exists_generator
  obtain ⟨W, k, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648⟩ := aux_decl_367 K f
  obtain ⟨A, a1, a2⟩ := aux_sym_9339 L
  obtain ⟨B, aux_sym_8407, aux_sym_6691⟩ := aux_sym_9339 K
  obtain ⟨S, s1, s2, aux_sym_7098, aux_sym_9858⟩ : ∃ S : Set (aux_sym_360 L), S.Finite ∧ R ⊆ S ∧ A ⊆ S ∧ B ⊆ aux_sym_9054 L ⁻¹' S := ⟨R ∪ A ∪ aux_sym_9054 L '' B,
    (f.union a1).union (aux_sym_8407.image _), fun _ m => .inl (.inl m), fun _ m => .inl (.inr m), fun w m => .inr ⟨w, m, rfl⟩⟩
  have aux_sym_9204 := aux_lem_28566 (algebraMap L K) s1
  let T : AddSubgroup (aux_sym_1905 L) := U Sᶜ ⊔ (aux_sym_225 (K := K) L).range ⊔ (W ⊓ U (aux_sym_9054 L ⁻¹' S)).comap (up K)
  let H := aux_decl_241 R S ((V (aux_sym_9054 L ⁻¹' R) k).comap (up K)) T
  have n : ∀ (v : aux_sym_360 K) (n : ℤ), (∀ w, aux_sym_9054 L w = aux_sym_9054 L v → (∑ g : Gal(K/L), if aux_sym_4713 g w = v then 1 else 0) = n) →
      Finsupp.single (aux_sym_9054 L v) n ∈ H := fun v n h => by
    obtain ⟨y, e⟩ := aux_sym_3006 aux_sym_9204 (fun w => if aux_sym_9054 L w ∈ R then 0 else Finsupp.single v 1 w) k
    obtain ⟨π, q⟩ := aux_sym_6691 (.single v 1)
    refine ⟨aux_sym_225 L y, by rw [AddSubgroup.mem_comap, aux_lem_19000]; exact sum_mem fun g _ => aux_mem_lem_294 g fun w m => (e w (s2 m)).2 (if_pos m) w rfl, aux_sym_225 L (π - y),
      AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right ⟨_, rfl⟩), fun t m => ?_⟩
    obtain ⟨w, rfl⟩ := aux_eq_lem_12791 (algebraMap L K) t
    have : Finsupp.single (aux_sym_9054 L v) n (aux_sym_9054 L w) = ∑ g : Gal(K/L), Finsupp.single v (1 : ℤ) (aux_sym_4713 g w) := by
      by_cases z : aux_sym_9054 L w = aux_sym_9054 L v
      · rw [z, Finsupp.single_eq_same, ← h w z]
        exact Finset.sum_congr rfl fun g _ => by rw [Finsupp.single_apply]; exact if_congr eq_comm rfl rfl
      · rw [Finsupp.single_eq_of_ne z]
        exact (Finset.sum_eq_zero fun g _ => Finsupp.single_eq_of_ne fun q : aux_sym_4713 g w = v => z (q ▸ (aux_eq_lem_10410 w g).symm)).symm
    rw [this, ← (r w m).2, ← (r w m).2]
    split_ifs with z
    · rw [add_zero, sum_eq_lem_352]
      exact Finset.sum_congr rfl fun g _ => ((e _ (show aux_sym_9054 L (aux_sym_4713 g w) ∈ S from (aux_eq_lem_10410 w g).symm ▸ z)).1.trans
        (if_neg (by rwa [aux_eq_lem_10410]))).symm
    · rw [← map_add, ← map_add, ← map_add, add_sub_cancel, sum_eq_lem_352]
      exact Finset.sum_congr rfl fun g _ => (q _ fun t => z (Set.mem_of_eq_of_mem (aux_eq_lem_10410 w g).symm (aux_sym_9858 t))).symm
  have n1 := fun w (h : aux_sym_2504 L w) => n w 1 fun _ => aux_sym_4293 h
  refine ⟨k, H, fun z m => ⟨z, aux_mem_lem_2258 _ m, 0, zero_mem _, fun v _ => by simp [aux_eq_lem_9086]⟩, fun v => ?_, fun v m =>
    ⟨0, zero_mem _, 0, zero_mem _, fun t q => by simp [Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem m q).symm]⟩, n1,
    not_forall.1 fun top => ?_⟩
  · obtain ⟨w, rfl⟩ := aux_eq_lem_12791 (algebraMap L K) v
    by_cases h : aux_sym_2504 L w
    · exact nsmul_mem (n1 w h) l
    obtain ⟨g, e⟩ := not_forall.1 h
    have x := all (fun _ => mem_zpowers_of_prime_card c (Classical.not_imp.1 e).2) (P := fun a => aux_sym_4713 a w = w) (aux_eq_lem_8509 w)
      fun a q => by rw [aux_eq_lem_8291, (Classical.not_imp.1 e).1, q]
    rw [Finsupp.smul_single, nsmul_one]
    refine n w l fun t q => ?_
    obtain ⟨a, rfl⟩ := aux_sym_10015 q.symm
    simp only [x, if_true, Finset.sum_const, Finset.card_univ, nsmul_one, ← Nat.card_eq_fintype_card, c]
  have aux_sym_5862 : ∀ x, x ∈ T := fun x => by
    obtain ⟨z, a, y, b, e⟩ := gen (H := H) (d := (aux_sym_3308 x).filter (· ∉ S)) fun v _ => top v
    rw [show x = x - z - y + z + y by abel]
    refine add_mem (add_mem (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left fun v m => ?_))
      (AddSubgroup.mem_sup_right ⟨aux_sym_3055 a, fun w m => (em (aux_sym_9054 L w ∈ R)).elim (aux_le_lem_7160 a w) fun q => (aux_iff_lem_843 _ w z).2 ?_⟩)) b
    · have := e v fun q => m (s2 q)
      rw [Finsupp.filter_apply_pos (· ∉ S) _ m, if_neg (show v ∉ S from m), aux_eq_lem_9086] at this
      rw [map_sub, map_sub, this]; ring
    · have := e _ q
      rwa [Finsupp.filter_apply_neg (· ∉ S) _ (not_not.2 m), if_pos (show aux_sym_9054 L w ∈ S from m), add_zero, eq_comm] at this
  let ρ := aux_sym_7793 L K
  have fx : ∀ c : aux_sym_1905 L, (ρ σ - 1) (up K c) = 0 := fun c => sub_eq_zero.2 (aux_eq_lem_15539 (σ.commutes _))
  have cyc : ∀ Y : AddSubgroup (aux_sym_1905 K), (∀ g : Gal(K/L), ∀ x ∈ Y, aux_decl_181 g x ∈ Y) → ∀ x, aux_decl_181 σ x - x ∈ Y → ∀ g : Gal(K/L), aux_decl_181 g x - x ∈ Y :=
    fun Y a x b => all s (aux_sym_9351 (sub_self x) (zero_mem Y)) fun g q => aux_sym_9351
      (by rw [map_sub, sub_add_sub_cancel]; rfl) (add_mem (a σ _ q) b)
  have aux_sym_4711 : ∀ (Y : Set (aux_sym_360 L)) x, aux_decl_181 σ x - x ∈ U (aux_sym_9054 L ⁻¹' Y) → ∃ e : aux_sym_4569 L, ∀ w, aux_sym_9054 L w ∈ Y → aux_sym_9054 L w ∉ R → aux_sym_61 w x = e (aux_sym_9054 L w) :=
    fun Y x a => ⟨(aux_sym_3308 (aux_sym_225 L x)).mapRange (· / l) (Int.zero_ediv _), fun w m q => by
      rw [Finsupp.mapRange_apply, aux_eq_lem_9086, ← (r w q).2, aux_lem_19000, map_sum, Finset.sum_congr rfl fun g _ => sub_eq_zero.1
        ((map_sub _ _ _).symm.trans (cyc _ (fun g _ => aux_sym_3629 g) x a g w m)), Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, c, nsmul_eq_mul, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.2 p.ne_zero)]⟩
  have nN : ∀ y, (∑ g, ρ g) y = up K (aux_sym_225 L y) := fun y => (AddMonoidHom.finsetSum_apply _ _ _).trans (aux_lem_19000 y).symm
  have o := (orderOf_eq_card_of_forall_mem_zpowers s).trans c
  obtain ⟨e1, -, e2⟩ := finrank_card_ne_zero_lem aux_sym_9204
  have le : V (aux_sym_9054 L ⁻¹' S) k ≤ W ⊓ U (aux_sym_9054 L ⁻¹' S) := le_inf ((aux_sym_10141 (Set.preimage_mono s2) le_rfl).trans aux_sym_3055) aux_le_lem_7160
  have H1 : U (aux_sym_9054 L ⁻¹' S)ᶜ ⊓ (∑ g, ρ g).ker ≤ (U (aux_sym_9054 L ⁻¹' S)ᶜ).map (ρ σ - 1 : AddMonoid.End (aux_sym_1905 K)) := fun x m => by
      have aux_sym_1112 : (∑ g, ρ g) (-x) = 0 := by rw [map_neg, show (∑ g, ρ g) x = 0 from (AddSubgroup.mem_inf.1 m).2, neg_zero]
      rw [nN] at aux_sym_1112
      obtain ⟨y, q⟩ := groupCohomology.exists_div_of_norm_eq_one s (x := u (-x)) ((algebraMap L K).injective
        ((congrArg u aux_sym_1112).trans (map_one (algebraMap L K)).symm))
      obtain ⟨y, q⟩ : ∃ y : aux_sym_1905 K, aux_decl_181 σ y - y = x := ⟨.ofMul y, by
        rw [← neg_inj, neg_sub]; exact aux_eq_lem_15539 ((aux_eq_lem_10330 (.ofMul y) (aux_decl_181 σ (.ofMul y))).trans q)⟩
      obtain ⟨e, t⟩ := aux_sym_4711 Sᶜ y (aux_sym_9351 q (AddSubgroup.mem_inf.1 m).1)
      obtain ⟨z, j⟩ := a2 e
      exact ⟨y - up K z, fun w v => by
        rw [map_sub, (r w fun i => v (s2 i)).2, j _ fun i => v (aux_sym_7098 i), t w v fun i => v (s2 i), sub_self],
        show (ρ σ - 1) (y - up K z) = x by rw [map_sub, fx, sub_zero]; exact q⟩
  have H2 : ∀ x, (ρ σ - 1) x ∈ W ⊓ U (aux_sym_9054 L ⁻¹' S) → ∃ e ∈ U (aux_sym_9054 L ⁻¹' S)ᶜ ⊓ (ρ σ - 1).ker, ∃ y,
      x - e - (∑ g, ρ g) y ∈ W ⊓ U (aux_sym_9054 L ⁻¹' S) := fun x m => by
      obtain ⟨z, q⟩ := aux_sym_9490 x (cyc W aux_sym_2416 x m.1)
      obtain ⟨e, t⟩ := aux_sym_4711 S x m.2
      obtain ⟨y, j⟩ := aux_sym_3006 s1 (fun v => if v ∈ R then 0 else e v - aux_sym_61 v z) k
      have aux_sym_10603 := aux_mem_lem_2258 (algebraMap L K) (show y ∈ V R k from fun v i => (j v (s2 i)).2 (if_pos i) v rfl)
      obtain ⟨_, i, z₃, aux_sym_5959, i0⟩ := AddSubgroup.mem_sup.1 (aux_sym_5862 (z + y))
      obtain ⟨z₁, aux_sym_7635, _, ⟨z₂, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 i
      refine ⟨up K z₁, ⟨fun w v => (aux_iff_lem_843 _ w _).2 (aux_sym_7635 _ v), fx z₁⟩, z₂, ?_⟩
      rw [nN, sub_sub, ← map_add, eq_sub_of_add_eq i0, map_sub, map_add,
        show x - (up K z + up K y - up K z₃) = up K z₃ - (up K z - x + up K y) by abel]
      refine sub_mem (AddSubgroup.mem_comap.1 aux_sym_5959) ⟨W.add_mem q (aux_sym_3055 aux_sym_10603), fun w v => (em (aux_sym_9054 L w ∈ R)).elim (aux_sym_4648 (add_mem q (aux_sym_3055 aux_sym_10603)) w) fun i => ?_⟩
      rw [map_add, map_sub, (r w i).2, (r w i).2, t w v i, (j _ v).1, if_neg i]
      ring
  have key : finrank ℤ ↥(U (aux_sym_9054 L ⁻¹' S)ᶜ ⊓ (W ⊓ U (aux_sym_9054 L ⁻¹' S))) ≤
      l * finrank ℤ ↥(U (aux_sym_9054 L ⁻¹' S)ᶜ ⊓ (ρ σ - 1).ker ⊓ (W ⊓ U (aux_sym_9054 L ⁻¹' S))) := aux_decl_70 p (D := ρ σ - 1) (N := ∑ g, ρ g) (E := U (aux_sym_9054 L ⁻¹' S)ᶜ) (V := W ⊓ U (aux_sym_9054 L ⁻¹' S)) (by
    rw [sub_add_cancel, ← IsCyclic.image_range_orderOf s, Finset.sum_image (by simpa using pow_injOn_Iio_orderOf), o]
    exact Finset.sum_congr rfl fun i _ => map_pow _ _ _) (by
    rw [mul_sub, mul_one, Finset.sum_mul, sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun _ => (map_mul ρ _ _).symm)
    (by rintro _ ⟨x, m, rfl⟩; exact AddSubgroup.sub_mem _ (aux_sym_3629 (R := Sᶜ) σ m) m)
    (fun x m => AddSubgroup.mem_inf.2 ⟨sub_mem (aux_sym_2416 σ x m.1) m.1, sub_mem (aux_sym_3629 σ m.2) m.2⟩) H1 H2
    fun z => (e2 k).1 (Nat.eq_zero_of_zero_dvd (z ▸ AddSubgroup.index_dvd_of_le (sup_le_sup_left le _)))
  obtain ⟨u1, aux_sym_8753⟩ := finrank_eq_lem_32 L
  obtain ⟨f1, f2⟩ := aux_decl_667 (H := U .univ) (up (L := L) K)
  have := (aux_sym_4260 (inf_le_left : U (aux_sym_9054 L ⁻¹' S)ᶜ ⊓ (W ⊓ U (aux_sym_9054 L ⁻¹' S)) ≤ _)).1
  have aux_sym_5336 := ((e2 k).2.ge.trans (aux_sym_4260 (inf_le_inf_left _ le)).2).trans (key.trans (Nat.mul_le_mul_left l ((aux_sym_4260 (K := (U .univ).map (up K))
    fun x m => by
      obtain ⟨z, q⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := L) (u x)).2 fun g => congrArg u (sub_eq_zero.1
        (cyc ⊥ (fun g x q => (congrArg _ q).trans (map_zero _)) x m.1.2 g))
      obtain ⟨y, rfl⟩ : ∃ y : aux_sym_1905 L, up K y = x := ⟨mk z fun i => aux_sym_436 x (by rw [← q, i, map_zero]), aux_eq_lem_15539 q⟩
      refine ⟨y, fun v _ => ?_, rfl⟩
      obtain ⟨w, rfl⟩ := aux_eq_lem_12791 (algebraMap L K) v
      exact (aux_iff_lem_843 _ w _).1 ((em _).elim (m.2.2 w) (m.1.1 w))).2.trans (Nat.le.intro f2))))
  have aux_sym_5555 := (finrank_eq_lem_32 K).2 (isTotallyComplex_of_algebra L K)
  rw [← finrank_mul_finrank ℚ L K, d, ← aux_sym_8753 ‹_›] at aux_sym_5555
  nlinarith [p.two_le]

omit [IsGalois L K]
variable (l) in
abbrev aux_decl_14 : AddSubgroup (aux_sym_1905 L) := (nsmulAddMonoidHom l).range
variable (l) in
def aux_sym_5458 (a : aux_sym_1905 L) (v : aux_sym_360 L) : Prop := ∃ c, aux_sym_2124 v (u (a - l • c) - 1) < aux_sym_2124 v l ^ l
theorem comap_le_of_prime_lem [IsTotallyComplex L] (p : l.Prime) {ζ : L} (z : IsPrimitiveRoot ζ l) {a : aux_sym_1905 L} (n : a ∉ aux_decl_14 l) (f : R.Finite)
    (r : ∀ v ∉ R, aux_sym_5458 l a v ∨ aux_sym_2124 v l = 1 ∧ aux_sym_61 v a = 0) : ∃ (k : ℕ) (H : AddSubgroup (aux_sym_4569 L)), V R k ⊔ aux_decl_14 l ≤ H.comap aux_sym_3308 ∧
      (∀ d, l • d ∈ H) ∧ (∀ v, v ∈ R ∨ aux_sym_5458 l a v → .single v 1 ∈ H) ∧ ∃ v, .single v 1 ∉ H := by
  have n' : ∀ b, b ^ l ≠ u a := fun b e => n ⟨mk b fun i => aux_sym_436 a (by rw [← e, i, zero_pow p.ne_zero]), aux_eq_lem_15539 ((aux_eq_lem_4865 _ _).trans e)⟩
  have i := X_pow_sub_C_irreducible_of_prime p n'
  have z' : (primitiveRoots l L).Nonempty := ⟨ζ, (mem_primitiveRoots p.pos).2 z⟩
  have := Fact.mk p
  obtain ⟨K, _, _, _, _, d, α, e⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra L K) (_ : IsGalois L K), finrank L K = l ∧
      ∃ α : K, α ^ l = algebraMap L K (u a) := ⟨(Polynomial.X ^ l - Polynomial.C (u a)).SplittingField, _, .of_module_finite L _, _,
    isGalois_of_isSplittingField_X_pow_sub_C z' i _, finrank_of_isSplittingField_X_pow_sub_C z' i _, _, rootOfSplitsXPowSubC_pow _ _⟩
  have c := (IsGalois.card_aut_eq_finrank L K).trans d
  have α0 : α ≠ 0 := fun q => aux_sym_436 (up K a) (e.symm.trans (by rw [q, zero_pow p.ne_zero]))
  have η : ∀ g : Gal(K/L), (α / g α) ^ l = 1 ∧ (g ≠ 1 → α / g α ≠ 1) := fun g => ⟨by
    rw [div_pow, ← map_pow, e, g.commutes, div_self ((map_ne_zero _).2 (aux_sym_436 a))], fun q t => by
    obtain ⟨b, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := L) α).2 (all (fun _ => mem_zpowers_of_prime_card c q) rfl
      fun h j => (congrArg g j).trans (eq_of_div_eq_one t).symm)
    exact n' b ((algebraMap L K).injective ((map_pow _ _ _).trans e))⟩
  have sp : ∀ w : aux_sym_360 K, aux_sym_5458 l a (aux_sym_9054 L w) → aux_sym_2504 L w := fun w ⟨b, q⟩ g t => by_contra fun j => by
    obtain ⟨m, m0, h, -⟩ := aux_ne_zero_lem_337 (algebraMap L K) w
    have q := pow_lt_pow_left₀ q zero_le' m0
    rw [← map_pow _ _ l, ← h, ← h, map_sub, map_one, aux_eq_lem_10330, map_div₀, ← e, aux_eq_lem_4865, map_pow, ← div_pow, map_pow, map_natCast, map_pow] at q
    obtain ⟨i, -, x, -⟩ := aux_sym_638 _ (z.map_of_injective (algebraMap L K).injective) p.pos q
    have aux_sym_10943 : ∀ y, aux_sym_2124 w (g y) = aux_sym_2124 w y := fun y => ((ring_hom_lem_26 w g).1 y).trans (congrArg (aux_sym_2124 · y) t)
    have y := Valuation.map_sub_lt _ x ((aux_sym_10943 _).trans_lt x)
    rw [map_sub g, map_pow g, g.commutes, sub_sub_sub_cancel_right, show ∀ s : L, α / algebraMap L K s - g (α / algebraMap L K s) =
      (α / g α - 1) * g (α / algebraMap L K s) from fun s => by
        rw [map_div₀, g.commutes, sub_mul, one_mul, div_mul_div_cancel₀ ((map_ne_zero g).2 α0)], map_mul, aux_sym_10943,
      aux_eq_lem_5538 _ p.ne_zero (aux_decl_395 _ (q.trans_le (pow_le_one' (aux_lem_11734 _ l) l))), mul_one] at y
    exact y.not_ge (aux_sym_6534 _ p.ne_zero (η g).1 ((η g).2 j))
  obtain ⟨k, H, h1, h2, h3, h4, h5⟩ := aux_sym_4494 p d f fun w m => (em (aux_sym_2504 L w)).elim aux_sym_2504.aux_sym_783 fun q => by
    obtain ⟨r1, r2⟩ := (r _ m).resolve_left fun j => q (sp w j)
    obtain ⟨g, t⟩ := not_forall.1 q
    have aux_sym_10943 : ∀ (h : Gal(K/L)) y, aux_sym_2124 w (h y) = aux_sym_2124 w y := all (fun _ => mem_zpowers_of_prime_card c (Classical.not_imp.1 t).2)
      (fun _ => rfl) fun h j y => (((ring_hom_lem_26 w g).1 _).trans (congrArg (aux_sym_2124 · _) (Classical.not_imp.1 t).1)).trans (j y)
    have v1 := aux_eq_lem_5538 (aux_sym_2124 w) p.ne_zero ((congrArg _ e).trans (aux_sym_8267.1 ((aux_iff_lem_843 _ w a).2 r2)))
    obtain ⟨π, o⟩ := aux_sym_3006 (Set.finite_singleton w) 1 0
    obtain ⟨j, o'⟩ : ∃ j, ¬ aux_sym_2124 w (algebraMap L K (Algebra.trace L K (u π / α ^ j))) < aux_sym_2124 w (u π) := not_forall.1 fun x => by
      have := (aux_sym_2124 w).map_sum_lt (s := Finset.range l) (f := fun j => algebraMap L K (Algebra.trace L K (u π / α ^ j)) * α ^ j)
        (aux_sym_1735 (aux_sym_436 π)) fun j _ => by rw [map_mul, map_pow, v1, one_pow, mul_one]; exact x j
      simp only [trace_eq_sum_automorphisms, Finset.sum_mul, map_div₀, map_pow, div_mul_eq_mul_div, mul_div_assoc, ← div_pow] at this
      rw [Finset.sum_comm, Finset.sum_eq_single 1 (fun h _ y => by
        rw [← Finset.mul_sum, (mul_eq_zero.1 ((geom_sum_mul _ l).trans (sub_eq_zero.2 (η h).1))).resolve_right
          (sub_ne_zero.2 ((η h).2 y)), mul_zero]) (by simp)] at this
      obtain ⟨m, -, h, -⟩ := aux_ne_zero_lem_337 (algebraMap L K) w
      have := (congrArg _ (map_natCast _ l).symm).trans ((h l).trans ((congrArg (· ^ m) r1).trans (one_pow m)))
      simp_all
    have aux_sym_6212 := (not_lt.1 o').antisymm (by
      rw [trace_eq_sum_automorphisms]
      exact Valuation.map_sum_le _ fun h _ => by rw [aux_sym_10943, map_div₀, map_pow, v1, one_pow, div_one])
    exact aux_sym_783 (x := mk _ fun y => aux_sym_1735 (aux_sym_436 π) (aux_sym_6212.trans (by rw [y, map_zero, map_zero]))) (aux_lem_198.2 (aux_sym_6212.symm.trans (aux_lem_198.1 (o w rfl).1)))
  have aux_sym_10106 := fun d => gen (H := H.comap (nsmulAddMonoidHom l)) (d := d) fun v _ => h2 v
  refine ⟨k, H, sup_le h1 (by rintro _ ⟨x, rfl⟩; exact aux_sym_9351 (H := H) (map_nsmul aux_sym_3308 l x) (aux_sym_10106 _)), aux_sym_10106,
    fun v q => q.elim (h3 v) fun q => ?_, h5⟩
  obtain ⟨w, rfl⟩ := aux_eq_lem_12791 (algebraMap L K) v
  exact h4 w (sp w q)

end aux_sym_6671.AuxNs465
