import Proofs.Computability.AlgHomPrimeComputable
import Proofs.IntermediateField.IntermediateFieldPolyFinrankLe2

namespace aux_sym_9224

variable {A : Type} [Primcodable A]
  {P Q : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop}

def aux_sym_387 {Ω : Type} (w : List Ω) (v : ℕ → Ω) (i : ℕ) : Ω := w.getD i (v (i - w.length))

theorem aux_eq_lem_1380 {Ω : Type} (v : ℕ → Ω) : aux_sym_387 [] v = v := by
  funext i; simp [aux_sym_387]

theorem eq_of_list_lem_134 {Ω : Type} (x : Ω) (w : List Ω) (v : ℕ → Ω) :
    aux_sym_387 (x :: w) v = fun i => Nat.casesOn i x (aux_sym_387 w v) := by
  funext i; cases i <;> simp [aux_sym_387]

theorem eq_of_list_lem_100 {Ω : Type} {w : List Ω} (v : ℕ → Ω) {i : ℕ} (h : i < w.length) :
    aux_sym_387 w v i = w[i] := by
  simp [aux_sym_387, h]

theorem aux_eq_lem_5425 {Ω : Type} {w : List Ω} {n : ℕ} (h : w.length = n) (v : ℕ → Ω) (i : ℕ) :
    aux_sym_387 w v (n + i) = v i := by
  subst h; simp [aux_sym_387]

theorem AuxNs344.aux_lem_20008 (h : AuxNs344 P) (e : ∀ a p [Fact p.Prime] v, P a p v ↔ Q a p v) :
    AuxNs344 Q := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a p _ v => (e a p v).symm.trans (h a p v)⟩

theorem AuxNs344.aux_decl_246 (h : AuxNs344 P) : AuxNs344 fun a p _ v => ¬ P a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun a => .not (φ a), aux_sym_7783.computable_lem_5 (Computable.const 3) hφ,
    fun a p _ v => by simp only [h, aux_sym_7387.aux_sym_305]⟩

theorem AuxNs344.aux_decl_400 (h : AuxNs344 P) (h' : AuxNs344 Q) :
    AuxNs344 fun a p _ v => P a p v ∧ Q a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  exact ⟨fun a => .and (φ a) (ψ a), aux_sym_7783.computable_lem_5 (Computable.const 4) (aux_sym_7783.computable_lem_5 hφ hψ),
    fun a p _ v => by simp only [h, h', aux_sym_7387.aux_sym_305]⟩

theorem AuxNs344.comp {B : Type} [Primcodable B] (h : AuxNs344 P) {g : B → A}
    (hg : Computable g) {l : B → List ℕ} (hl : Computable l) :
    AuxNs344 fun b p _ v => P (g b) p fun i => v ((l b).getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => .aux_sym_9758 (l b) (φ (g b)),
    aux_sym_7783.computable_lem_5 (Computable.const 6) (aux_sym_7783.computable_lem_5 (aux_sym_7783.aux_decl_126 hl) (hφ.comp hg)),
    fun a p _ v => by simp only [h, aux_sym_7387.aux_sym_305]⟩

theorem AuxNs344.index {B : Type} [Primcodable B] (h : AuxNs344 P) {g : B → A}
    (hg : Computable g) : AuxNs344 fun b p _ v => P (g b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => φ (g b), hφ.comp hg, fun a p _ v => h _ p v⟩

theorem AuxNs344.const {q : A → Prop} (hq : ComputablePred q) :
    AuxNs344 fun a _ _ _ => q a := by
  classical
  exact ((AuxNs2075.aux_lem_591 hq AuxNs2075.aux_sym_256 AuxNs2075.aux_sym_62).eq AuxNs2075.aux_sym_256).aux_lem_20008 fun a p _ v => by
    by_cases h : q a <;> simp [h]

theorem list_iff_of_prime_lem (p : ℕ) [Fact p.Prime] (n : ℕ) (φ : aux_sym_7387) (v : ℕ → PadicAlgCl p) :
    (aux_sym_7387.ex^[n] φ).aux_sym_305 p v ↔ ∃ w : List (PadicAlgCl p), w.length = n ∧ φ.aux_sym_305 p (aux_sym_387 w v) := by
  induction n generalizing φ with
  | zero => simp [aux_eq_lem_1380]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨w, hw, x, hx⟩
      exact ⟨x :: w, by simp [hw], by rwa [eq_of_list_lem_134]⟩
    · rintro ⟨_ | ⟨x, w⟩, hw, hx⟩
      · simp at hw
      · exact ⟨w, by simpa using hw, x, by rwa [eq_of_list_lem_134] at hx⟩

theorem AuxNs344.list_eq_of_computable_lem_2 (h : AuxNs344 P) {n : A → ℕ} (hn : Computable n) :
    AuxNs344 fun a p _ v => ∃ w : List (PadicAlgCl p), w.length = n a ∧ P a p (aux_sym_387 w v) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => aux_sym_7387.ex^[n a] (φ a), (aux_sym_7783.iterate (h := fun _ c => Nat.pair 5 c)
    (aux_sym_7783.computable_lem_5 (Computable.const 5) Computable.snd) hn hφ).of_eq fun a => ?_,
    fun a p _ v => by simp only [h, list_iff_of_prime_lem]⟩
  beta_reduce
  induction n a with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, aux_sym_7387.aux_sym_293]

theorem AuxNs344.mem_of_computable_list_lem_5 {B : Type} [Primcodable B]
    {R : A × B → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop} (h : AuxNs344 R)
    {l : A → List B} (hl : Computable l) :
    AuxNs344 fun a p _ v => ∀ b ∈ l a, R (a, b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .and (φ (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (aux_sym_7783.foldr hl (h := fun a b s => Nat.pair 4 (Nat.pair (φ (a, b)).aux_sym_293 s))
      (s := fun _ => (aux_sym_7387.eq (.nat 0) (.nat 0)).aux_sym_293)
      (aux_sym_7783.computable_lem_5 (Computable.const 4) (aux_sym_7783.computable_lem_5
        (hφ.comp (Computable.fst.pair (aux_sym_7783.aux_decl_90 Computable.snd))) (aux_sym_7783.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [aux_sym_7387.aux_sym_305]
    | cons b l ih => rw [List.forall_mem_cons, ih, h]; rfl

theorem AuxNs344.aux_lem_284 (h : AuxNs344 P) (h' : AuxNs344 Q) :
    AuxNs344 fun a p _ v => P a p v ∨ Q a p v :=
  (h.aux_decl_246.aux_decl_400 h'.aux_decl_246).aux_decl_246.aux_lem_20008 fun _ _ _ _ => by tauto

theorem AuxNs344.aux_lem_508 (h : AuxNs344 P) (h' : AuxNs344 Q) :
    AuxNs344 fun a p _ v => P a p v → Q a p v :=
  (h.aux_decl_400 h'.aux_decl_246).aux_decl_246.aux_lem_20008 fun _ _ _ _ => by tauto

theorem AuxNs344.iff (h : AuxNs344 P) (h' : AuxNs344 Q) :
    AuxNs344 fun a p _ v => P a p v ↔ Q a p v :=
  ((h.aux_lem_508 h').aux_decl_400 (h'.aux_lem_508 h)).aux_lem_20008 fun _ _ _ _ => by tauto

theorem AuxNs344.list_eq_of_computable_lem_3 (h : AuxNs344 P) {n : A → ℕ} (hn : Computable n) :
    AuxNs344 fun a p _ v => ∀ w : List (PadicAlgCl p), w.length = n a → P a p (aux_sym_387 w v) :=
  (h.aux_decl_246.list_eq_of_computable_lem_2 hn).aux_decl_246.aux_lem_20008 fun _ _ _ _ => by simp

theorem AuxNs344.mem_of_computable_list_lem_2 {B : Type} [Primcodable B] {R : primeDef_38 (A × B)} (h : AuxNs344 R)
    {l : A → List B} (hl : Computable l) : AuxNs344 fun a p _ v => ∃ b ∈ l a, R (a, b) p v :=
  (h.aux_decl_246.mem_of_computable_list_lem_5 hl).aux_decl_246.aux_lem_20008 fun _ _ _ _ => by simp

theorem AuxNs344.lt_of_computable_lem_3 {R : primeDef_38 (A × ℕ)} (h : AuxNs344 R) {n : A → ℕ} (hn : Computable n) :
    AuxNs344 fun a p _ v => ∀ i < n a, R (a, i) p v :=
  (h.mem_of_computable_list_lem_5 (aux_sym_7783.aux_lem_230 hn)).aux_lem_20008 fun _ _ _ _ => by simp

theorem AuxNs344.lt_of_computable_lem_6 {R : primeDef_38 (A × ℕ)} (h : AuxNs344 R) {n : A → ℕ} (hn : Computable n) :
    AuxNs344 fun a p _ v => ∃ i < n a, R (a, i) p v :=
  (h.mem_of_computable_list_lem_2 (aux_sym_7783.aux_lem_230 hn)).aux_lem_20008 fun _ _ _ _ => by simp

theorem AuxNs344.aux_lem_30518 {ι : Type} [Finite ι] {R : ι → primeDef_38 A} (h : ∀ i, AuxNs344 (R i)) :
    AuxNs344 fun a p _ v => ∀ i, R i a p v := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, AuxNs344 fun a p _ v => ∀ i ∈ s, R i a p v from
    (this Finset.univ).aux_lem_20008 fun _ _ _ _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (AuxNs2075.aux_sym_256.eq AuxNs2075.aux_sym_256).aux_lem_20008 fun _ _ _ _ => by simp
  | insert i s _ ih => exact ((h i).aux_decl_400 ih).aux_lem_20008 fun _ _ _ _ => by simp

theorem AuxNs344.aux_exists_lem_276 {ι : Type} [Finite ι] {R : ι → primeDef_38 A} (h : ∀ i, AuxNs344 (R i)) :
    AuxNs344 fun a p _ v => ∃ i, R i a p v :=
  (AuxNs344.aux_lem_30518 fun i => (h i).aux_decl_246).aux_decl_246.aux_lem_20008 fun _ _ _ _ => by simp

section
open Polynomial

noncomputable def aux_decl_710 {Ω : Type} [Field Ω] (n : ℕ) (u : ℕ → Ω) (z : Ω) : Ω :=
  ∑ i ∈ Finset.range n, u i * z ^ i

theorem aeval_eq_of_poly_alg_hom_lem_15 {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {n : ℕ} {u : ℕ → Ω} {g : F[X]}
    (hg : g.degree < n) (h : ∀ i < n, u i = algebraMap F Ω (g.coeff i)) :
    aux_decl_710 n u = fun z => aeval z g := by
  funext z
  by_cases aux_sym_6713 : g = 0
  · subst aux_sym_6713
    exact (Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.1 hi)]).trans
      (map_zero _).symm
  rw [aeval_eq_sum_range' ((natDegree_lt_iff_degree_lt aux_sym_6713).2 hg)]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi), Algebra.smul_def]

theorem AuxNs2075.aux_decl_710 {F : AuxStruct18 A} (h : AuxNs2075 F) {n : A → ℕ} (hn : Computable n) :
    AuxNs2075 fun a p _ v => aux_decl_710 (n a) v (F a p v) :=
  AuxNs2075.finset_sum_mem_of_computable_lem ((AuxNs2075.aux_sym_353 Computable.snd).mul ((h.comp Computable.fst).pow Computable.snd)) hn

theorem AuxNs344.alg_hom_coeff_lt_of_prime_lem {n : A → ℕ} (hn : Computable n)
    {C : A → ∀ (p : ℕ) [Fact p.Prime], ℕ → PadicAlgCl p → Prop}
    {R : A → ∀ (p : ℕ) [Fact p.Prime], (PadicAlgCl p → PadicAlgCl p) → (ℕ → PadicAlgCl p) → Prop}
    (hC : AuxNs344 fun (x : A × ℕ) p _ v => C x.1 p x.2 (v x.2))
    (hR : AuxNs344 fun a p _ v => R a p (aux_decl_710 (n a) v) fun i => v (n a + i)) :
    AuxNs344 fun a p _ v => ∃ g : ℚ_[p][X], g.degree < n a ∧
      (∀ i < n a, C a p i (algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i))) ∧
      R a p (fun z => aeval z g) v := by
  refine (((((AuxNs2075.aux_sym_353 Computable.snd).aux_sym_363.aux_decl_400 hC).lt_of_computable_lem_3 hn).aux_decl_400 hR).list_eq_of_computable_lem_2 hn).aux_lem_20008
    fun a p _ v => ⟨?_, ?_⟩
  · rintro ⟨w, hw, h1, h2⟩
    choose! c hc using fun i hi => (h1 i hi).1
    have aux_sym_8282 : ∀ i < n a, aux_sym_387 w v i = algebraMap ℚ_[p] (PadicAlgCl p)
        ((∑ i ∈ Finset.range (n a), monomial i (c i)).coeff i) := fun i hi => by
      simp [coeff_monomial, hi, hc i hi]
    have hd : (∑ i ∈ Finset.range (n a), monomial i (c i)).degree < n a :=
      (degree_lt_iff_coeff_zero _ _).2 fun m hm => by
        simp [coeff_monomial, hm]
    refine ⟨_, hd, fun i hi => aux_sym_8282 i hi ▸ (h1 i hi).2, ?_⟩
    simpa only [aeval_eq_of_poly_alg_hom_lem_15 hd aux_sym_8282, aux_eq_lem_5425 hw] using h2
  · rintro ⟨g, hg, h1, h2⟩
    have hw : ((List.range (n a)).map fun i =>
      algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i)).length = n a := by simp
    have aux_sym_8282 : ∀ i < n a, aux_sym_387 ((List.range (n a)).map fun i =>
        algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i)) v i =
        algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i) := fun i hi => by
      rw [eq_of_list_lem_100 _ (hw.symm ▸ hi)]; simp
    refine ⟨_, hw, fun i hi => ⟨⟨_, (aux_sym_8282 i hi).symm⟩, (aux_sym_8282 i hi).symm ▸ h1 i hi⟩, ?_⟩
    simpa only [aeval_eq_of_poly_alg_hom_lem_15 hg aux_sym_8282, aux_eq_lem_5425 hw] using h2

theorem AuxNs344.aeval_lt_of_prime_computable_lem {n : A → ℕ} (hn : Computable n)
    {R : A → ∀ (p : ℕ) [Fact p.Prime], (PadicAlgCl p → PadicAlgCl p) → (ℕ → PadicAlgCl p) → Prop}
    (hR : AuxNs344 fun a p _ v => R a p (aux_decl_710 (n a) v) fun i => v (n a + i)) :
    AuxNs344 fun a p _ v => ∃ g : ℚ_[p][X], g.degree < n a ∧ R a p (fun z => aeval z g) v :=
  (AuxNs344.alg_hom_coeff_lt_of_prime_lem hn (C := fun _ _ _ _ z => z = z)
    ((AuxNs2075.aux_sym_353 Computable.snd).eq (AuxNs2075.aux_sym_353 Computable.snd)) hR).aux_lem_20008 fun _ _ _ _ => by simp

end

theorem intermediate_field_finrank_le_lem_4 :
    AuxNs344 fun (a : ℕ × List (ℕ × ℕ)) p _ v =>
      Module.finrank ℚ_[p] (IntermediateField.adjoin ℚ_[p] {z | ∃ x ∈ a.2, z = v x.1}) ≤ a.1 ∧
      ∃ γ ∈ aux_sym_34 (Set.range (algebraMap ℚ_[p] (PadicAlgCl p))), ∀ x ∈ a.2, γ (v x.1) = v x.2 := by
  have h1 := AuxNs344.aeval_lt_of_prime_computable_lem (A := ℕ × List (ℕ × ℕ)) Computable.fst
    (R := fun a _ _ f v => f (v 0) = v 0 ^ a.1)
    (((AuxNs2075.aux_sym_353 (by fun_prop)).aux_decl_710 Computable.fst).eq
      ((AuxNs2075.aux_sym_353 (by fun_prop)).pow Computable.fst))
  have h2 := AuxNs344.aeval_lt_of_prime_computable_lem (A := ℕ × List (ℕ × ℕ)) (n := fun a => a.1 + 1) (by fun_prop)
    (R := fun a _ _ f v => f (v 0) = 0 ∧ f (v 1) ≠ 0)
    ((((AuxNs2075.aux_sym_353 (by fun_prop)).aux_decl_710 (by fun_prop)).eq AuxNs2075.aux_sym_256).aux_decl_400
      (((AuxNs2075.aux_sym_353 (by fun_prop)).aux_decl_710 (by fun_prop)).eq AuxNs2075.aux_sym_256).aux_decl_246)
  have hn : Computable fun a : (ℕ × List (ℕ × ℕ)) × ℕ × ℕ => a.1.1 := aux_sym_7783.aux_decl_90 Computable.fst
  have h3 := AuxNs344.aeval_lt_of_prime_computable_lem hn
    (R := fun a _ _ f v => f (v 0) = v (2 + a.2.1) ∧ f (v 1) = v (2 + a.2.2))
    ((((AuxNs2075.aux_sym_353 (aux_sym_7783.add hn (Computable.const 0))).aux_decl_710 hn).eq
        (AuxNs2075.aux_sym_353 (aux_sym_7783.add hn (aux_sym_7783.add (Computable.const 2) (aux_sym_7783.aux_decl_90 Computable.snd))))).aux_decl_400
      (((AuxNs2075.aux_sym_353 (aux_sym_7783.add hn (Computable.const 1))).aux_decl_710 hn).eq
        (AuxNs2075.aux_sym_353 (aux_sym_7783.add hn (aux_sym_7783.add (Computable.const 2) (aux_sym_7783.snd Computable.snd))))))
  refine ((h1.aux_decl_400 (h2.aux_decl_246.aux_decl_400 (h3.mem_of_computable_list_lem_5 Computable.snd))).list_eq_of_computable_lem_2 (Computable.const 2)).aux_lem_20008
    fun a p _ v => ?_
  rw [IntermediateFieldPolyNs24.iff_of_list_lem_11 a.2 (fun x => v x.1) (fun x => v x.2) a.1]
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨aux_sym_387 w v 0, aux_sym_387 w v 1, by simpa only [aux_eq_lem_5425 hw] using h⟩
  · rintro ⟨θ, θ', h⟩
    exact ⟨[θ, θ'], rfl, by simp only [aux_eq_lem_5425 (w := [θ, θ']) (n := 2) rfl]; exact h⟩

theorem poly_norm_le_lem :
    AuxNs344 fun (a : ℕ × ℕ) p _ v =>
      (minpoly ℚ_[p] (v 0)).natDegree ≤ a.1 ∧ ‖v 0‖ < ‖(2 : PadicAlgCl p)‖ ^ a.2 := by
  have h1 := AuxNs344.alg_hom_coeff_lt_of_prime_lem (A := (ℕ × ℕ) × ℕ) Computable.snd
    (C := fun a p _ i c => c = 0 ∨ ¬ ∃ z : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) z =
      2 ^ (a.1.2 * (a.2 - i)) / c)
    (R := fun a _ _ f v => f (v 0) = v 0 ^ a.2)
    (((AuxNs2075.aux_sym_353 Computable.snd).eq AuxNs2075.aux_sym_256).aux_lem_284
      (((AuxNs2075.aux_decl_223 2).pow (aux_sym_7783.mul (aux_sym_7783.snd (aux_sym_7783.aux_decl_90 Computable.fst))
        (aux_sym_7783.aux_sym_60 (aux_sym_7783.snd Computable.fst) Computable.snd))).aux_decl_448 (AuxNs2075.aux_sym_353 Computable.snd)).alg_hom_eq_lem_3.aux_decl_246)
    (((AuxNs2075.aux_sym_353 (aux_sym_7783.add Computable.snd (Computable.const 0))).aux_decl_710 Computable.snd).eq
      ((AuxNs2075.aux_sym_353 (aux_sym_7783.add Computable.snd (Computable.const 0))).pow Computable.snd))
  refine (h1.lt_of_computable_lem_6 (n := fun a => a.1 + 1) (by fun_prop)).aux_lem_20008 fun a p _ v => ?_
  rw [IntermediateFieldPolyNs24.poly_norm_iff_lem _ _ (pow_pos (norm_pos_iff.2 two_ne_zero) _)]
  simp only [IntermediateFieldPolyNs24.alg_hom_norm_iff_lem, ← pow_mul]

theorem AuxNs344.prime_list_exists_lem [Primcodable aux_sym_4014] {e : AuxNs2209} (he : aux_sym_7037 e) (h : AuxNs344 P) :
    ComputablePred fun x : A × ℕ × List aux_sym_4014 =>
      ∃ _ : Fact x.2.1.Prime, P x.1 x.2.1 fun i => e x.2.1 (x.2.2.getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine (aux_sym_7783.aux_lem_18339 he.sat (g := fun x : A × ℕ × List aux_sym_4014 => ((x.2.1, (φ x.1).aux_sym_293), x.2.2))
    (((aux_sym_7783.aux_decl_90 Computable.snd).pair (hφ.comp Computable.fst)).pair (aux_sym_7783.snd Computable.snd))).of_eq
    fun x => ⟨?_, ?_⟩
  · rintro ⟨hp, ψ, e, hs⟩
    exact ⟨hp, (h _ _ _).2 (aux_sym_7387.aux_lem_21362 e ▸ hs)⟩
  · rintro ⟨hp, hs⟩
    exact ⟨hp, _, rfl, (h _ _ _).1 hs⟩

end aux_sym_9224
