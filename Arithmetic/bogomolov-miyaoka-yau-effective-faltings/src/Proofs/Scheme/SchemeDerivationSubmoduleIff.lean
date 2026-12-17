import Proofs.Scheme.SchemeDerivationSubmoduleEqZero
import Proofs.Scheme.SchemeDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs99

open AuxNs6291 AuxNs5946 Scheme IsLocalRing
open scoped Classical TensorProduct

section

variable {E K : Type} [Field E] [Field K] [Algebra E K] {Q : ValuationSubring E} {V : ValuationSubring K} {x : K}

theorem aux_lem_1295 (h : Scheme.AuxNs4698 Q V) {c : Q} : residue Q c = 0 ↔ algebraMap E K c ∈ V.nonunits := by
  rw [residue_eq_zero_iff, alg_hom_iff_of_scheme_lem_2 h, ValuationSubring.coe_mem_nonunits_iff]

theorem aux_lem_823 (h : Scheme.AuxNs4698 Q V) {c d : Q} (k : x - algebraMap E K c ∈ V.nonunits)
    (l : x - algebraMap E K d ∈ V.nonunits) : residue Q c = residue Q d := by
  rw [← sub_eq_zero, ← map_sub, aux_lem_1295 h, AddSubgroupClass.coe_sub, map_sub]
  exact sub_sub_sub_cancel_left _ _ x ▸ sub_mem l k

theorem AuxNs3584.up {A B : Set E} (h : AuxNs3584 A B) {S : Subring K} (hA : ∀ a ∈ A, algebraMap E K a ∈ V)
    (hB : ∀ a ∈ B, algebraMap E K a ∈ V) (hS : aux_sym_305 V S) (k : ∀ a ∈ B, algebraMap E K a ∈ S) :
    ∀ a ∈ A, algebraMap E K a ∈ S := fun a ha => by
  obtain ⟨s, s1, s2, aux_sym_7098⟩ := h (V.comap (algebraMap E K)) hA hB a ha
  replace s2 : algebraMap E K s ∉ V.nonunits := mt (alg_hom_iff_of_scheme_lem_2 fun _ => Iff.rfl).1 s2
  have := mul_mem (hS _ (k s s1) s2) (k _ aux_sym_7098)
  rwa [map_mul, inv_mul_cancel_left₀ (aux_sym_6611 s2).1] at this

def flat (V : ValuationSubring K) (D : Derivation E K K) : Subring K where
  carrier := {z | z ∈ V ∧ D z ∈ V.nonunits}
  mul_mem' a b := ⟨mul_mem a.1 b.1, D.leibniz _ _ ▸ add_mem (aux_lem_2140 a.1 b.2) (aux_lem_2140 b.1 a.2)⟩
  one_mem' := ⟨one_mem _, by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, map_add D _ _ ▸ add_mem a.2 b.2⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  neg_mem' a := ⟨neg_mem a.1, map_neg D _ ▸ neg_mem a.2⟩

theorem of_derivation_lem_227 (D : Derivation E K K) : aux_sym_305 V (flat V D) := fun s a b =>
  ⟨(aux_sym_6611 b).2, D.leibniz_inv s ▸ aux_lem_2140 (neg_mem (pow_mem (aux_sym_6611 b).2 2)) a.2⟩

end

structure aux_sym_3628 {F K₀ : Type} (K : Type) [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra K₀ K] [Algebra aux_sym_7787 K]
    {O : ValuationSubring F} {n : ℕ} (B : Fin n → Subalgebra O K₀) (Q : ValuationSubring aux_sym_7787) where
  i : Fin n
  P : aux_sym_9762 aux_sym_7787 K
  π : B i →+* Q
  h : ∀ b : B i, algebraMap K₀ K b - algebraMap aux_sym_7787 K (π b) ∈ P.R.nonunits

theorem aux_sym_216 : auxDef_3559 := by
  intro hS hL aux_sym_5344 sc F K₀ _ _ _ _ hK K _ _ _ _ _ _ _ _ X d hadj hx hd O Q ι hO hQ hι n B θ δ S N G g hG hg r i e he aux_sym_8036
  replace aux_sym_5344 := fun j => aux_sym_5344 F K₀ hK K X d hadj hx hd O Q ι hO hQ hι (B j) (θ j) (S.patch j)
  replace sc := fun j => sc F K₀ hK K X d hadj hx hd O Q ι hO hQ hι (B j) (θ j) (S.patch j)
  have aux_sym_8370 := ((aux_decl_453 hS hL).aux_sym_7349 F K₀ hK K X d hadj hx hd 2).1
  let φ := algebraMap K₀ K
  let c := algebraMap aux_sym_7787 K
  let A (j : Fin n) := ring K (B j : Set K₀) Q
  have aux_sym_8248 : ∀ a, φ (algebraMap F K₀ a) = c (algebraMap F aux_sym_7787 a) := fun a =>
    (IsScalarTower.algebraMap_apply F K₀ K a).symm.trans (IsScalarTower.algebraMap_apply F aux_sym_7787 K a)
  have aux_sym_8287 : ∀ j, ∀ b ∈ B j, φ b ∈ A j := fun j b k => Subring.subset_closure (.inl ⟨b, k, rfl⟩)
  have mQ : ∀ j, ∀ a ∈ Q, c a ∈ A j := fun j b k => Subring.subset_closure (.inr ⟨b, k, rfl⟩)
  have le : ∀ j (T : Subring K), (∀ b ∈ B j, φ b ∈ T) → (∀ a ∈ Q, c a ∈ T) → A j ≤ T := fun j T a b =>
    Subring.closure_le.2 (Set.union_subset (fun _ ⟨x, k, e⟩ => e ▸ a x k) fun _ ⟨x, k, e⟩ => e ▸ b x k)
  have aux_sym_1303 : ∀ W : ValuationSubring K, Scheme.AuxNs4698 Q W → Scheme.AuxNs4698 O (W.comap φ) := fun W h a =>
    (show φ _ ∈ W ↔ _ from aux_sym_8248 a ▸ h _).trans (hQ a)
  have cm : ∀ (W : ValuationSubring K) a, φ a ∈ W.nonunits ↔ a ∈ (W.comap φ).nonunits := fun W a =>
    alg_hom_iff_of_scheme_lem_2 fun _ => Iff.rfl
  have t0 : ∀ j, φ (θ j) ≠ 0 := fun j => (map_ne_zero φ).2 (S.patch j).ne
  have aux_sym_6206 : ∀ i j (W : ValuationSubring K) T, (A i : Set K) ⊆ W → (A j : Set K) ⊆ W → aux_sym_305 W T → A j ≤ T → A i ≤ T :=
    fun i j W T a b s k => le i T ((S.aux_sym_6206 i j).1.up (fun x l => a (aux_sym_8287 i x l)) (fun x l => b (aux_sym_8287 j x l)) s
      fun x l => k (aux_sym_8287 j x l)) fun x l => k (mQ j x l)
  have ratio : ∀ i j (W : ValuationSubring K), (A i : Set K) ⊆ W → (A j : Set K) ⊆ W → φ (θ i) / φ (θ j) ∈ W :=
    fun i j W a b => map_div₀ φ _ _ ▸ (S.aux_sym_6206 i j).2 (W.comap φ) (fun x l => a (aux_sym_8287 i x l)) fun x l => b (aux_sym_8287 j x l)
  have aux_sym_1508 : ∀ j (b : B j), X.D (φ b) / φ (θ j) = φ (δ j b) := fun j b => by rw [S.aux_sym_1508, map_div₀, hd]
  have gen : ∀ j (P : aux_sym_9762 aux_sym_7787 K), (A j : Set K) ⊆ P.R → (∃ b : B j, φ (δ j b) ∉ P.R.nonunits) ∧
      P.aux_sym_61 (φ (θ j)) = -X.K P := fun j P h => by
    have o : AuxNs2369.Over F (P.R.comap φ) := fun a => show φ _ ∈ P.R from aux_sym_8248 a ▸ P.alg_hom_fld_13 _
    have h' : (B j : Set K₀) ⊆ P.R.comap φ := fun x l => h (aux_sym_8287 j x l)
    obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := S.gen j _ o h'
    rw [← cm, map_div₀, ← hd] at aux_sym_6691
    refine ⟨⟨⟨b, aux_sym_8407⟩, aux_sym_1508 j _ ▸ aux_sym_6691⟩, ?_⟩
    obtain ⟨z, D, aux_sym_7014, -, aux_sym_619, aux_sym_2634, aux_sym_6603, h_step_14060⟩ := aux_sym_350 hL X P
    have sp := AuxNs1602.aux_sym_143 hS hK hadj
    have := (hS.fld_39 F K₀ aux_sym_7787 K hK AuxNs1602.aux_lem_19239 hadj).1
    obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := AuxNs1602.aux_lem_47 (F := F) hL sp X hx P (fun k => P.ne_top (eq_top_iff.2 fun a _ =>
      Submodule.span_induction (fun _ ⟨x, e⟩ => e ▸ (k.ge trivial : x ∈ P.R.comap φ)) (zero_mem _) (fun _ _ _ _ => add_mem)
        (fun a y _ l => Algebra.smul_def a y ▸ mul_mem (P.alg_hom_fld_13 a) l) (sp a))) aux_sym_7014 D aux_sym_619
    have l : φ _ ∈ P.R := (S.patch j).loc _ o h' y aux_sym_2778
    rw [map_div₀, ← hd, aux_sym_2634, hL.aux_sym_1768, P.aux_iff_lem_967 (div_ne_zero (mul_ne_zero aux_sym_6603 y2) (t0 j)),
      P.aux_eq_lem_10546 hL.aux_sym_7194 (mul_ne_zero aux_sym_6603 y2) (t0 j), hL.aux_sym_7194 _ _ _ _ _ aux_sym_6603 y2] at l
    rw [aux_sym_2634, mul_comm, mul_div_assoc] at aux_sym_6691
    have := mt (aux_lem_2140 (AuxNs1602.aux_sym_1272 hL P aux_sym_7014 D aux_sym_619 _ (h' aux_sym_8407))) aux_sym_6691
    rw [← aux_sym_6020 hL, P.aux_iff_lem_967 (div_ne_zero aux_sym_6603 (t0 j)), P.aux_eq_lem_10546 hL.aux_sym_7194 aux_sym_6603 (t0 j)] at this
    omega
  let _ : Algebra O Q := ι.toAlgebra
  have h_step_1969 : ∀ j (a : O), φ (algebraMap O (B j) a) = c (ι a) := fun j a => (aux_sym_8248 a).trans (congrArg c (hι a).symm)
  let μ (j : Fin n) : Q ⊗[O] B j →ₐ[O] K := Algebra.TensorProduct.productMap
    { c.comp Q.subtype with commutes' := fun a => (congrArg c (hι a)).trans (IsScalarTower.algebraMap_apply F _ K a).symm }
    { φ.comp (B j).val.toRingHom with commutes' := fun a => (IsScalarTower.algebraMap_apply F K₀ K a).symm }
  have h_step_47665 : ∀ j (a : Q) (b : B j), μ j (a ⊗ₜ b) = c a * φ b := fun _ _ _ => rfl
  have h_step_6124 : ∀ j, Function.Injective (μ j) := fun j => (injective_iff_map_eq_zero _).2 fun τ h => by
    obtain ⟨k, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq τ
    simpa [TensorProduct.smul_tmul'] using (sc j).2 _ (TensorProduct.mk O Q (B j) 1).toAddMonoidHom
      (fun a b => (TensorProduct.tmul_smul a 1 b).trans (algebraMap_smul Q a _).symm) k a b
      (by simpa only [map_sum, h_step_47665, Algebra.smul_def] using h)
  have μs : ∀ j, ∀ a ∈ A j, ∃ τ, μ j τ = a := fun j => le j (μ j).toRingHom.range
    (fun b k => ⟨1 ⊗ₜ ⟨b, k⟩, by simpa using h_step_47665 j 1 ⟨b, k⟩⟩) fun a k => ⟨⟨a, k⟩ ⊗ₜ 1, by simpa using h_step_47665 j ⟨a, k⟩ 1⟩
  choose V hV using fun P : aux_sym_9762 aux_sym_7787 K => aux_lem_10021 Q P.alg_hom_fld_13 fun a k =>
    ⟨_, (aux_sym_6020 hL ..).1 (P.aux_sym_1310 hL.aux_sym_7926 ((hL.aux_sym_1768 ..).1 k))⟩
  have on : ∀ p : aux_sym_3628 K B Q, (A p.i : Set K) ⊆ V p.P := fun p => le p.i (V p.P).toSubring
    (fun b k => ((hV _).mem _).2 ⟨_, (p.π _).2, p.h ⟨b, k⟩⟩) fun a => ((hV _).aux_sym_325 a).2
  have aux_sym_10396 := fun (p : aux_sym_3628 K B Q) b => aux_lem_13917 (hV _).le (p.h b)
  have pt : ∀ j (e : B j →+* ResidueField Q), (∀ a, e (algebraMap O _ a) = residue Q (ι a)) → ∃ P π h,
      ∀ b, residue Q ((⟨j, P, π, h⟩ : aux_sym_3628 K B Q).π b) = e b := fun j e k =>
    have ⟨P, π, h⟩ := aux_sym_5344 j e k
    ⟨P, π, fun b => (h b).2.1 ▸ (aux_sym_6020 hL ..).1 (P.aux_sym_1310 hL.aux_sym_7926 (h b).1), fun b => (h b).2.2⟩
  choose P π hπ hr using fun l => pt (i l) (e l) (he l).1
  have aux_sym_1626 : ∀ p p' : aux_sym_3628 K B Q, (∃ j, A j ≤ aux_sym_3679 Q (V p.P) (V p'.P)) → (A p.i : Set K) ⊆ V p'.P ∧
      ∀ b : B p.i, φ b - c (p.π b) ∈ (V p'.P).nonunits := fun p p' ⟨j, k⟩ =>
    have l := aux_sym_6206 p.i j _ _ (on p) (fun x l => (k l).1) (of_scheme_lem_430 (hV _).aux_sym_325 (hV _).aux_sym_325) k
    ⟨fun x k => (l k).2.1, fun b => have ⟨_, _, _, _, u, v⟩ := l (aux_sym_8287 _ b b.2)
      move (hV _).aux_sym_325 (hV _).aux_sym_325 (aux_sym_10396 p b) u v⟩
  by_contra dep
  obtain ⟨κ, _, p, a, aux_sym_6434, rel, ⟨q₀, unit⟩, node⟩ := aux_sym_357 (fun (p : aux_sym_3628 K B Q) j => p.π (g p.i j))
    (fun p p' => ∃ j, A j ≤ aux_sym_3679 Q (V p.P) (V p'.P)) (fun p p' k => ⟨k.imp fun j k x l =>
      have ⟨a, b, c, d, e, f⟩ := k l; ⟨b, a, c, d, f, e⟩, by
      obtain ⟨aux_sym_5336, aux_sym_5555⟩ := aux_sym_1626 p p' k
      have u0 := ratio _ _ _ (on p') aux_sym_5336
      obtain ⟨-, -, u, u1, aux_sym_8753, -⟩ := (hV _).aux_sym_3679 u0
      refine ⟨residue Q (⟨u, u1⟩ * ⟨u, u1⟩), fun j => (aux_lem_823 (hV _).aux_sym_325 (aux_sym_5555 _) ?_).trans (map_mul _ _ _)⟩
      convert aux_mem_lem_1456 (mul_mem u0 u0) (on p' (aux_sym_8287 _ _ (g _ j).2)) (aux_mem_lem_1456 u0 u0 aux_sym_8753 aux_sym_8753) (aux_sym_10396 p' _) using 2
      · have := t0 p'.i
        simp only [hg, map_div₀, map_pow]
        field_simp
      · simp⟩) (fun a j ha => by
      have := (AuxNs875 F O hO).1
      have lo : ∀ x ∈ maximalIdeal O, ι x ∈ maximalIdeal Q := fun x n =>
        Q.coe_mem_nonunits_iff.1 (hι x ▸ (alg_hom_iff_of_scheme_lem_2 hQ).2 (O.coe_mem_nonunits_iff.2 n))
      have : IsLocalHom (algebraMap O Q) := ⟨fun x k => by_contra fun n => lo x n k⟩
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
      have h_step_47251 : (ϖ : F) ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
      obtain ⟨i, hi⟩ : ∃ i, ∀ u ∈ maximalIdeal Q, ¬u ⊗ₜ[O] (1 : B i) ∣ ∑ l, a l ⊗ₜ[O] g i l := by
        by_contra! h
        choose u u1 aux_sym_8753 using h
        obtain ⟨v, aux_sym_6589⟩ := (IsBezout.isPrincipal_of_FG _ (Submodule.fg_span (Set.finite_range u))).principal
        obtain ⟨y, aux_sym_2778, y2⟩ := SchemeIntermediateFieldNs4.aux_decl_44 hϖ.maximalIdeal_eq (Submodule.span_le.2 (Set.range_subset_iff.2 u1)
          (aux_sym_6589.ge (Submodule.mem_span_singleton_self v))) a j ha
        have h1 := (hG.2.2 fun l => y l / ϖ).2 (fun i => ?_) j
        · refine hϖ.not_isUnit (isUnit_of_mul_isUnit_right (x := ⟨_, h1⟩) ?_)
          rwa [show (⟨_, h1⟩ * ϖ : O) = y j from Subtype.ext (div_mul_cancel₀ _ h_step_47251)]
        obtain ⟨b, hb⟩ := y2 (B i) (g i) (Ideal.mem_span_singleton.2 ((map_dvd Algebra.TensorProduct.includeLeftRingHom
          (Ideal.mem_span_singleton.1 (aux_sym_6589.le (Submodule.subset_span ⟨i, rfl⟩)))).trans (aux_sym_8753 i)))
        have h2 : ∑ l, (y l : F) • (g i l : K₀) = (ϖ : F) • (b : K₀) := (map_sum (B i).val _ _).symm.trans
          (congrArg (B i).val hb)
        have h3 : (∑ l, ((y l : F) / ϖ) • G l) / θ i ^ 2 = b := by
          rw [← inv_smul_smul₀ h_step_47251 (b : K₀), ← h2, Finset.smul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun l _ => by rw [smul_smul, smul_div_assoc, div_eq_inv_mul, hg]
        exact h3 ▸ b.2
      obtain ⟨W, aux_sym_3055, aux_sym_2416⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (B i).toSubring)
        (.span {algebraMap O (B i) ϖ}) fun k => hi _ (lo ϖ hϖ.not_isUnit) (IsUnit.dvd (by
          have : IsUnit (algebraMap O (B i) ϖ) := Ideal.span_singleton_eq_top.1 k
          have := this.map (Algebra.TensorProduct.includeRight (R := O) (A := Q))
          rwa [AlgHom.commutes] at this))
      have h0 : μ i (∑ l, a l ⊗ₜ[O] g i l) ∈ A i := by
        rw [map_sum]
        exact sum_mem fun l _ => mul_mem (mQ i _ (a l).2) (aux_sym_8287 i _ (g i l).2)
      obtain ⟨k, aux_sym_5336, ⟨ε, h_step_49238, h_step_35845⟩, -⟩ := (sc i).1 ⟨W, fun x => ⟨fun l => by_contra fun n => by
          have n' := O.inv_mem_nonunits_iff.2 (.inr n)
          obtain ⟨y, e⟩ := Ideal.mem_span_singleton'.1 (hϖ.maximalIdeal_eq.le ((O.coe_mem_nonunits_iff
            (a := ⟨_, O.nonunits_subset n'⟩)).1 n'))
          have := aux_lem_2140 (mul_mem l (aux_sym_3055 ((B i).algebraMap_mem y))) (aux_sym_2416 ⟨_, Ideal.mem_span_singleton_self _, rfl⟩)
          change algebraMap F K₀ x * algebraMap F K₀ y * algebraMap F K₀ ϖ ∈ _ at this
          rw [mul_assoc, ← map_mul, ← map_mul, show (y : F) * ϖ = x⁻¹ from congrArg Subtype.val e,
            mul_inv_cancel₀ fun e : x = 0 => n (e ▸ zero_mem O), map_one] at this
          exact aux_lem_24094 this, fun l => aux_sym_3055 ((B i).algebraMap_mem ⟨x, l⟩)⟩, aux_sym_3055⟩ _
        (fun k => hi 0 (zero_mem _) (by rw [h_step_6124 i (k.trans (map_zero _).symm)]; exact dvd_zero _)) fun P h => (hL.aux_sym_1768 ..).1
          (le i P.R.toSubring (fun b k => (hL.aux_sym_1768 ..).2 (h b k)) (fun a _ => P.alg_hom_fld_13 a) h0)
      have hk : k ∈ Q := by_contra fun n => by
        have n' := Q.inv_mem_nonunits_iff.2 (.inr n)
        obtain ⟨τ, e⟩ := μs i _ aux_sym_5336
        refine hi ⟨_, Q.nonunits_subset n'⟩ (Q.coe_mem_nonunits_iff.1 n') ⟨τ, h_step_6124 i ?_⟩
        rw [map_mul, h_step_47665, e, OneMemClass.coe_one, map_one, mul_one, ← Algebra.smul_def,
          inv_smul_smul₀ fun e : k = 0 => n (e ▸ zero_mem Q)]
      let ψ : B i →+* A i := (φ.comp (B i).val.toRingHom).codRestrict _ fun b => aux_sym_8287 i b b.2
      obtain ⟨P, π, h, hr⟩ := pt i (ε.comp ψ) fun a =>
        (congrArg ε (Subtype.ext (h_step_1969 i a))).trans (h_step_49238 _ (mQ i _ (ι a).2))
      refine ⟨⟨i, P, π, h⟩, (residue_ne_zero_iff_isUnit _).1 fun z => h_step_35845 ?_⟩
      rw [show (⟨_, aux_sym_5336⟩ : A i) = ⟨_, mQ i k hk⟩ * ∑ l, ⟨_, mQ i _ (a l).2⟩ * ψ (g i l) from Subtype.ext (by
        simp [Algebra.smul_def, h_step_47665, ψ, c]), map_mul, map_sum]
      refine mul_eq_zero_of_right _ (.trans ?_ z)
      simp only [map_sum, map_mul, hr, c, h_step_49238, RingHom.comp_apply])
    (fun l => ⟨i l, P l, π l, hπ l⟩) (fun l l' k => aux_sym_8036 l l' fun b => by
      obtain ⟨aux_sym_5336, aux_sym_5555⟩ := aux_sym_1626 ⟨_, _, _, hπ l⟩ ⟨_, _, _, hπ l'⟩ k
      obtain ⟨o, o'⟩ := And.intro (on ⟨_, _, _, hπ l'⟩) (aux_sym_10396 ⟨_, _, _, hπ l'⟩)
      obtain ⟨s, s1, s2, aux_sym_7098⟩ := (S.aux_sym_6206 (i l) (i l')).1 ((V (P l')).comap φ) (fun x k => aux_sym_5336 (aux_sym_8287 _ x k))
        (fun x k => o (aux_sym_8287 _ x k)) b b.2
      refine ⟨⟨s, s1⟩, ⟨_, aux_sym_7098⟩, fun z => s2 ((cm ..).1 ((aux_sym_8780 (o' ⟨s, s1⟩)).2
        ((aux_lem_1295 (hV _).aux_sym_325).1 ((hr ..).trans z)))), rfl, ?_⟩
      rw [← hr, ← hr, ← hr, ← map_mul]
      refine aux_lem_823 (hV _).aux_sym_325 ?_ (o' _)
      simpa using aux_mem_lem_1456 (o (aux_sym_8287 _ s s1)) (aux_sym_5336 (aux_sym_8287 _ _ b.2)) (o' ⟨s, s1⟩) (aux_sym_5555 b)) (by simpa only [← hr] using dep)
  have h_step_4755 := fun q => (on (p q)).trans (hV _).le
  obtain ⟨f, f1, f2⟩ := aux_sym_889 hL (P := fun q => (p q).P) (fun q q' k => aux_sym_6434 q q' ⟨_, fun x l =>
      (show (p q).P = (p q').P from k) ▸ (hV _).aux_sym_3679 (on (p q) l)⟩) (fun q => t0 (p q).i) (fun q => (gen _ _ (h_step_4755 q)).2)
    (fun q => a q) (G := fun j => φ (G j)) (fun q j => (p q).π (g _ j)) (aux_sym_8370 ▸ Submodule.span_le.2 fun _ ⟨y, k, e⟩ => by
      obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((hG.2.1 y).1 k)
      rw [← e, map_sum]
      refine sum_mem fun j _ => ?_
      rw [Algebra.smul_def, map_mul, aux_sym_8248, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    (fun q j => by simpa only [hg, map_div₀, map_pow] using (p q).h (g _ j)) fun j => by
      simpa using congrArg Q.subtype (congrFun rel j)
  have aux_sym_7863 : ∀ i j z, f * φ (θ j) * z = φ (θ j) / φ (θ i) * (f * φ (θ i) * z) := fun i j z => by
    have := t0 i
    field_simp
  refine aux_decl_348 (Q := Q) (fun k => hO (eq_top_iff.2 fun a _ => (hQ a).1 (k.ge trivial))) A (fun j => φ (θ j)) f
    (fun q => (p q).P.R) (fun q => V (p q).P) q₀ _ t0 (fun j => ?_) (fun q => hV _) (on _)
    (fun j q q' k => aux_sym_6434 q q' ⟨j, k⟩) (fun W k => (S.cover _ (aux_sym_1303 W k)).imp fun j l =>
      le j W.toSubring l fun a => (k a).2) aux_sym_6206 (fun j W aux_sym_3055 aux_sym_2416 => ?_) (fun j ⟨W, aux_sym_3055, aux_sym_2416⟩ z aux_sym_7014 aux_sym_619 aux_sym_2634 => ?_)
    (fun j q k z aux_sym_7014 aux_sym_619 => ?_) fun k s s1 s2 aux_sym_7098 => ?_
  · obtain ⟨s, hs⟩ := (B j).fg_iff_finiteType.2 (S.patch j).fin
    refine ⟨φ '' s, s.finite_toSet.image _, le_antisymm (le j _ (fun b k => ?_) fun a k =>
      Subring.subset_closure (.inr ⟨a, k, rfl⟩)) (Subring.closure_mono (Set.union_subset_union_left _
        (Set.image_mono (hs ▸ Algebra.subset_adjoin))))⟩
    refine Subring.mem_comap.1 (Subring.closure_le.2 ?_ (Algebra.mem_adjoin_iff.1 (hs.ge k)))
    rintro a (⟨a, rfl⟩ | k)
    exacts [Subring.subset_closure (.inr ⟨_, (ι a).2, (h_step_1969 j a).symm⟩), Subring.subset_closure (.inl ⟨a, k, rfl⟩)]
  · obtain ⟨w, s, Z, s1, s2, aux_sym_7098⟩ := S.aux_sym_7363 _ (aux_sym_1303 W aux_sym_3055)
    refine ⟨w, φ s, φ '' Z, ?_⟩
    simp only [← map_pow, ← map_div₀, cm]
    exact ⟨fun j => aux_sym_8287 j _ (s1 j).1, (aux_sym_7098 _ j fun x k => aux_sym_2416 (aux_sym_8287 j x k)).1 s2, fun k => le j _ ((s1 j).2.up
      (fun x k => aux_sym_2416 (aux_sym_8287 j x k)) s2 (of_scheme_lem_430 aux_sym_3055 aux_sym_3055) fun x l => k ⟨x, l, rfl⟩) fun a l =>
        ⟨(aux_sym_3055 a).2 l, (aux_sym_3055 a).2 l, a, l, by simp [c]⟩, fun j U k l _ ⟨x, y, e⟩ =>
          e ▸ (aux_sym_7098 _ j fun x l => k (aux_sym_8287 j x l)).2 l y⟩
  · obtain ⟨k, aux_sym_5336, -, U, u1, aux_sym_8753, aux_sym_10939, b, aux_sym_8407, aux_sym_6691⟩ := (sc j).1 ⟨_, aux_sym_1303 W aux_sym_3055, fun x k => aux_sym_2416 (aux_sym_8287 j x k)⟩ _ aux_sym_2634 fun P h => by
      have h' : (A j : Set K) ⊆ P.R := le j P.R.toSubring (fun b k => (hL.aux_sym_1768 ..).2 (h b k)) fun a _ => P.alg_hom_fld_13 a
      rw [← hL.aux_sym_1768]
      by_cases k : P ∈ Set.range fun q => (p q).P
      · obtain ⟨q, rfl⟩ := k
        exact aux_sym_7863 _ j z ▸ mul_mem (ratio _ _ _ h' (h_step_4755 q)) ((aux_iff_lem_732 (f2 q z (aux_sym_619 q h'))).2 (mul_mem ((p q).P.alg_hom_fld_13 _)
          (aux_lem_3550 hL (t0 _) (gen _ _ (h_step_4755 q)).2 (h' aux_sym_7014))))
      · exact mul_mem ((hL.aux_sym_1768 ..).2 (add_neg_cancel (X.K P) ▸ P.aux_sym_1014 hL.aux_sym_7194 (f1 P k) (.inr (gen j P h').2.ge)))
          (h' aux_sym_7014)
    rw [Algebra.smul_def, ← mul_assoc] at aux_sym_5336 aux_sym_10939
    exact ⟨k, aux_sym_5336, U, u1, le j U.toSubring aux_sym_8753 fun a => (u1 a).2, aux_sym_10939, fun l =>
      have ⟨_, _, a, a1, a2, _⟩ := l (aux_sym_8287 j b aux_sym_8407); aux_sym_6691 a a1 a2⟩
  · have e : ∀ z, ((c (a q) / φ (θ (p q).i)) • X.D) z = c (a q) * (X.D z / φ (θ (p q).i)) := fun z => by
      rw [Derivation.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc]
    refine aux_sym_7863 _ j z ▸ aux_lem_2140 (ratio _ _ _ k (on _)) ((aux_sym_8780 (aux_lem_13917 (hV _).le (f2 q z aux_sym_619))).2 (e z ▸
      (aux_sym_6206 j _ _ _ k (on (p q)) (of_derivation_lem_227 _) (le _ _ (fun b l => ⟨on _ (aux_sym_8287 _ b l), ?_⟩) fun a l =>
        ⟨on _ (mQ _ a l), by simp [c]⟩) aux_sym_7014).2))
    rw [e, aux_sym_1508 _ ⟨b, l⟩]
    rcases node q with h | ⟨l', h⟩
    · exact mul_comm (φ _) _ ▸ aux_lem_2140 (on _ (aux_sym_8287 _ _ (δ _ _).2))
        ((aux_lem_1295 (hV _).aux_sym_325).1 ((residue_eq_zero_iff _).2 h))
    · refine aux_lem_2140 (k (mQ j _ (a q).2)) ((aux_sym_8780 (aux_sym_10396 _ _)).2 ((aux_lem_1295 (hV _).aux_sym_325).1 ?_))
      generalize (⟨b, l⟩ : B (p q).i) = b
      revert b
      exact h ▸ fun b => (hr l' _).trans ((he l').2 b)
  · specialize f2 q₀
    specialize h_step_4755 q₀
    generalize p q₀ = p at *
    have eq : ∀ {x u v}, x - c u ∈ p.P.R.nonunits → x - c v ∈ p.P.R.nonunits → u = v := fun {x u v} k l =>
      sub_eq_zero.1 (aux_eq_zero_lem_13 p.P.alg_hom_fld_13 (map_sub c u v ▸ sub_sub_sub_cancel_left _ _ x ▸ sub_mem l k))
    let π : B p.i →ₐ[O] Q := { p.π with
      commutes' := fun a => Subtype.ext (eq (p.h _) (by rw [h_step_1969]; exact sub_self (c (ι a)) ▸ zero_mem _)) }
    let ρ := Algebra.TensorProduct.productMap (.id O Q) π
    have hρ : ∀ τ, μ p.i τ - c (ρ τ) ∈ p.P.R.nonunits := fun τ => by
      induction τ with
      | tmul a b => simpa [h_step_47665, ρ, mul_sub, c, φ, π] using aux_lem_2140 (p.P.alg_hom_fld_13 a) (p.h b)
      | add a b k l => simpa [add_sub_add_comm] using add_mem k l
    obtain ⟨σ, σ1, σ2⟩ := ((hV _).mem s).1 (on p s1)
    choose τ hτ using fun b : B p.i => μs _ _ (aux_sym_7098 _ (sub_mem (aux_sym_8287 _ b b.2) (mQ _ _ (p.π b).2)) (p.h b))
    refine aux_lem_43 (aux_lem_16462 (mt (Q.coe_mem_nonunits_iff).1 (not_not.2 unit)) (mt ((aux_sym_8780 (aux_lem_13917 (hV _).le σ2)).trans
      (alg_hom_iff_of_scheme_lem_2 (hV _).aux_sym_325)).2 s2)) (S.bound p.i Q p.π _ (fun b => ρ (τ b)) ((gen _ _ h_step_4755).1.imp fun b k l =>
        k (by simpa [l] using p.h (δ _ b))) (fun b => eq (hρ _) ?_) fun M _ _ D h h0 b b' => ?_)
    · have := f2 _ (p.h b)
      rw [map_sub, X.D.map_algebraMap, sub_zero, aux_sym_1508] at this
      convert aux_lem_2140 (p.P.alg_hom_fld_13 k) (add_mem (aux_lem_2140 (h_step_4755 s1) this) (aux_lem_2140 (p.P.alg_hom_fld_13 (a q₀))
        (aux_mem_lem_1456 (h_step_4755 s1) (h_step_4755 (aux_sym_8287 _ _ (δ _ b).2)) σ2 (p.h _)))) using 1
      simp only [hτ, map_mul, c, φ]
      ring
    · obtain ⟨L, l⟩ := aux_decl_186 π D h fun a => h0 _ ⟨a, rfl⟩
      refine (l _ _).symm.trans ((congrArg L (h_step_6124 _ ?_)).trans (l _ _))
      simp only [map_mul, map_sub, h_step_47665, hτ, OneMemClass.coe_one, map_one]
      change _ * (_ - c (p.π _) * _) = _ * (_ - c (p.π _) * _)
      ring

end aux_sym_5167.AuxNs6225.AuxNs99
