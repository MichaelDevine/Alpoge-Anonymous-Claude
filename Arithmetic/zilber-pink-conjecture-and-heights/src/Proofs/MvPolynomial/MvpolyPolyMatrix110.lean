import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly15
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleInjective2

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_4729.K.AuxNs3201
open MvPolynomial Matrix Set Function
open scoped Classical
variable {α β σ ι : Type} [AuxNs165 ℂ α] [AuxNs165 ℂ β] {R R' d : ℕ} {S S' : α → Prop}

theorem aux_sym_8505 {z : ℂ} (l : R ≤ R') (h : aux_sym_1701 R z) : aux_sym_1701 R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans l, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 l), a.2.2.2⟩
theorem aux_lem_13945 {n : ℕ} (l : n ≤ R) (p : 1 ≤ R) : aux_sym_1701 R (n : ℂ) := by
  refine ⟨Polynomial.X - Polynomial.C (n : ℤ), Polynomial.X_sub_C_ne_zero (n : ℤ), by rwa [Polynomial.natDegree_X_sub_C], fun i => ?_, by simp⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, abs_le]
  split_ifs <;> omega
theorem sum_of_card_lem_2 {κ : Type} [Fintype κ] (m : κ → ι →₀ ℕ) (c : Fintype.card κ ≤ R) (p : 1 ≤ R) (t : ∀ μ, (m μ).sum (fun _ e => e) ≤ R) :
    AuxNs30 R (∑ μ, monomial (m μ) (1 : ℂ)) := ⟨totalDegree_finsetSum_le fun μ _ => (totalDegree_monomial_le _ _).trans (t μ), fun n => by
  simp only [coeff_sum, coeff_monomial, Finset.sum_boole]
  exact aux_lem_13945 ((Finset.card_filter_le _ _).trans c) p⟩
theorem aux_sym_10128 (p : 1 ≤ R) (i : ι) : AuxNs30 R (X i : MvPolynomial ι ℂ) := by
  simpa [X] using sum_of_card_lem_2 (fun _ : Unit => Finsupp.single i 1) p p fun _ => by simpa
theorem mvpoly_lem_195 (p : 1 ≤ R) : AuxNs30 R (0 : MvPolynomial ι ℂ) := by simpa using sum_of_card_lem_2 (ι := ι) Empty.elim (Nat.zero_le R) p nofun
theorem mvpoly_lem_253 (p : 1 ≤ R) : AuxNs30 R (1 : MvPolynomial ι ℂ) := by simpa using sum_of_card_lem_2 (fun _ : Unit => (0 : ι →₀ ℕ)) p p fun _ => by simp
theorem aux_lem_23951 (l : R ≤ R') (h : aux_sym_7604 R S) : aux_sym_7604 R' S := fun w a w' a' e => h w a w' a' fun P Q p q =>
  e P Q ⟨p.1.trans l, fun m => aux_sym_8505 l (p.2 m)⟩ ⟨q.1.trans l, fun m => aux_sym_8505 l (q.2 m)⟩
theorem aux_lem_3590 (h : aux_sym_7604 R S) (h' : aux_sym_7604 R S') : aux_sym_7604 R fun a => S a → S' a := fun w a w' a' e u v =>
  h' w a w' a' e (u (h w' a' w a (fun P Q p q => (e P Q p q).symm) v))
theorem aux_lem_32890 (h : aux_sym_7604 R S) (h' : aux_sym_7604 R S') : aux_sym_7604 R fun a => S a ∧ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem aux_sym_3666 (h : aux_sym_7604 R S) (h' : aux_sym_7604 R S') : aux_sym_7604 R fun a => S a ∨ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem aux_sym_6892 {ι : Sort _} {S : ι → α → Prop} (h : ∀ i, aux_sym_7604 R (S i)) : aux_sym_7604 R fun a => ∀ i, S i a := fun w a w' a' e u i => h i w a w' a' e (u i)
theorem aux_eq_lem_6585 {P Q} (p : AuxNs30 R P) (q : AuxNs30 R Q) {f g : α → ℂ} (a : ∀ x, ev x P = f x) (b : ∀ x, ev x Q = g x) : aux_sym_7604 R fun x => f x = g x :=
  fun _ x _ x' e u => (a x').symm.trans (((e P Q p q).1 ((a x).trans (u.trans (b x).symm))).trans (b x'))
theorem aux_sym_7748 (p : 1 ≤ R) (h : aux_sym_7604 R S) (f : β → α) {j : AuxNs165.ι ℂ α → AuxNs165.ι ℂ β} (i : Injective j) (c : ∀ b, AuxNs165.e b ∘ j = AuxNs165.e (f b)) :
    aux_sym_7604 R fun b => S (f b) := fun w b w' b' e => h w _ w' _ fun P Q u v => by
  have r : ∀ P, AuxNs30 R P → AuxNs30 R (rename j P : MvPolynomial _ ℂ) := fun P u => ⟨(totalDegree_rename_le _ _).trans u.1, fun m => by
    by_cases z : (rename j P).coeff m = 0
    · exact z ▸ (mvpoly_lem_195 p).2 m
    obtain ⟨n, rfl, -⟩ := coeff_rename_ne_zero j P m z
    exact (coeff_rename_mapDomain j i P n).symm ▸ u.2 n⟩
  simpa only [ev, eval_rename, c] using e _ _ (r P u) (r Q v)
theorem aux_exists_lem_516 (aux_sym_3597 : auxDef_12621) (b : aux_sym_6058 R) (p : aux_decl_368 ℂ α ≤ R) (q : aux_decl_368 ℂ β ≤ R) {S : α × β → Prop} (h : aux_sym_7604 R S) :
    aux_sym_7604 (A 1 R) fun a => ∃ b, S (a, b) := fun w a w' a' e ⟨x, u⟩ => (aux_sym_3597 α β R b p q w a w' a' e x).imp fun _ v => h _ _ _ _ v u
theorem aux_lem_24859 (aux_sym_3597 : auxDef_12621) (b : aux_sym_6058 R) (p : aux_decl_368 ℂ α ≤ R) (q : aux_decl_368 ℂ β ≤ R) {S : α × β → Prop} (h : aux_sym_7604 R S) :
    aux_sym_7604 (A 1 R) fun a => ∀ b, S (a, b) := fun w a w' a' e u x => (aux_sym_3597 α β R b p q w' a' w a (fun P Q p q => (e P Q p q).symm) x).elim
  fun y v => h _ _ _ _ (fun P Q p q => (v P Q p q).symm) (u y)
theorem aux_eq_lem_3800 : aux_decl_368 ℂ (α × β) = aux_decl_368 ℂ α + aux_decl_368 ℂ β := Fintype.card_sum
theorem card_eq_lem_87 [Fintype σ] : aux_decl_368 ℂ (σ → ℂ) = Fintype.card σ := (Fintype.card_prod σ Unit).trans (mul_one _)
theorem aux_le_lem_2368 (j R : ℕ) : R ≤ A j R := id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R
theorem aux_eq_lem_5506 (i j R : ℕ) : A i (A j R) = A (i + j) R := (iterate_add_apply _ i j R).symm
theorem aux_sym_6657 {a b c : Type} : Injective (Sum.elim (Sum.map .inl id) (.inl ∘ .inr) : (a ⊕ b) ⊕ c → (a ⊕ c) ⊕ b) := by
  rintro ((_ | _) | _) ((_ | _) | _) <;> simp
variable [Fintype σ]
theorem aux_eq_lem_7368 (p : 1 ≤ R) (j : σ) {Q} (q : AuxNs30 R Q) {g : α × (σ → ℂ) → ℂ} (b : ∀ x, ev x Q = g x) : aux_sym_7604 R fun t => t.2 j = g t :=
  aux_eq_lem_6585 (α := α × (σ → ℂ)) (P := (X (Sum.inr (j, ())) : MvPolynomial (AuxNs165.ι ℂ α ⊕ σ × Unit) ℂ)) (aux_sym_10128 p _) q (fun _ => by exact eval_X _) b
theorem aux_sym_2889 (p : 1 ≤ R) (j : σ) : aux_sym_7604 R fun t : (α × (σ → ℂ)) × (σ → ℂ) => t.2 j = t.1.2 j :=
  aux_eq_lem_7368 (α := α × (σ → ℂ)) p j (Q := (X (Sum.inl (Sum.inr (j, ()))) : MvPolynomial ((AuxNs165.ι ℂ α ⊕ σ × Unit) ⊕ σ × Unit) ℂ)) (aux_sym_10128 p _)
    fun _ => by exact eval_X _
theorem aeval_eq_zero_of_card_lem (c : Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) :
    aux_sym_7604 R fun u : ((σ → Fin (d + 1)) → ℂ) × (σ → ℂ) => aeval u.2 (aux_sym_5331 d u.1) = 0 :=
  aux_eq_lem_6585 (sum_of_card_lem_2 (ι := ((σ → Fin (d + 1)) × Unit) ⊕ σ × Unit) (fun μ => .single (.inl (μ, ())) 1 + (ex μ).mapDomain fun i => .inr (i, ())) c
    (le_of_add_le_left t) fun μ => by
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
        Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
      exact (add_le_add le_rfl (aux_lem_7908 μ)).trans t) (mvpoly_lem_195 (le_of_add_le_left t)) (fun x => (map_sum _ _ _).trans ((Finset.sum_congr rfl
        fun μ _ => by
          rw [eval_monomial, map_smul, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _,
            map_one, one_mul, one_mul]
          exact congrArg₂ (· * ·) ((Finsupp.prod_single_index (by exact pow_zero _)).trans (pow_one _))
            (Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _)).trans (map_sum (aeval x.2) _ _).symm)) fun _ => map_zero _
theorem small (aux_sym_3597 : auxDef_12621) (wt : auxDef_5996) (aux_sym_638 : complexDef_149) (b : aux_sym_6058 R) {S : α × (σ → ℂ) → Prop} (h : aux_sym_7604 R S) (s : Fintype.card σ ≤ R)
    (c : aux_decl_368 ℂ α + Fintype.card (σ → Fin (d + 1)) + Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) {a : α}
    (al : auxDef_6426 ℂ R a) (g : (σ → Fin (d + 1)) → ℂ) {i Z v} {U : Set ((σ → Fin (d + 1)) → ℂ)}
    (e : ∀ v, aux_sym_5331 d g * aux_sym_5331 d v ∈ vanishingIdeal ℂ {x | S (a, x)} ↔ v ∈ U) (u : aux_sym_10005 U i Z v ∧ ∀ c', aux_sym_10005 U i Z c' → c' = v) (μ) :
    aux_sym_1701 (A 6 R) (v μ) := by
  have p := le_of_add_le_left t
  have z := aeval_eq_zero_of_card_lem (le_of_add_le_right c) t
  have c1 : aux_decl_368 ℂ ((σ → Fin (d + 1)) → ℂ) ≤ R := card_eq_lem_87.trans_le (le_of_add_le_right c)
  have c2 : aux_decl_368 ℂ (α × ((σ → Fin (d + 1)) → ℂ)) ≤ R := by rw [aux_eq_lem_3800, card_eq_lem_87]; exact le_of_add_le_left c
  have aux_sym_10146 : aux_decl_368 ℂ ((α × ((σ → Fin (d + 1)) → ℂ)) × ((σ → Fin (d + 1)) → ℂ)) ≤ R := by rwa [aux_eq_lem_3800, aux_eq_lem_3800, card_eq_lem_87]
  have l := fun j {x} (h : x ≤ R) => h.trans (aux_le_lem_2368 j R)
  have h1 : aux_sym_7604 (A 1 R) fun t : (α × _) × _ => aux_sym_10005 {v | aux_sym_5331 d t.1.2 * aux_sym_5331 d v ∈ vanishingIdeal ℂ {x | S (t.1.1, x)}} i Z t.2 := by
    simp only [aux_sym_10005, mem_setOf, mem_vanishingIdeal_iff, map_mul, mul_eq_zero]
    exact aux_lem_32890 (aux_lem_24859 aux_sym_3597 b aux_sym_10146 (card_eq_lem_87.trans_le s) (aux_lem_3590 (aux_sym_7748 p h (fun t => (t.1.1.1, t.2)) ((Sum.inl_injective.comp
      Sum.inl_injective).sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)) (aux_sym_3666 (aux_sym_7748 p z (fun t => (t.1.1.2, t.2))
        ((Sum.inl_injective.comp Sum.inr_injective).sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)) (aux_sym_7748 p z
          (fun t => (t.1.2, t.2)) (Sum.inr_injective.sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)))))
      (aux_lem_32890 (aux_eq_lem_7368 (l 1 p) i (mvpoly_lem_253 (l 1 p)) fun _ => map_one _) (aux_sym_6892 fun j => aux_sym_6892 fun _ =>
        aux_eq_lem_7368 (l 1 p) j (mvpoly_lem_195 (l 1 p)) fun _ => map_zero _))
  have h2 := aux_lem_32890 (aux_lem_23951 (aux_le_lem_2368 1 _) h1) (aux_lem_24859 aux_sym_3597 (l 1 b) (l 1 aux_sym_10146) (l 1 c1) (aux_lem_3590 (aux_sym_7748 (l 1 p) h1 (fun t : (_ × _) × _ => (t.1.1, t.2))
    (Sum.inl_injective.sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)) (aux_sym_6892 (aux_sym_2889 (l 1 p)))))
  rw [aux_eq_lem_5506] at h2
  have h3 := aux_exists_lem_516 aux_sym_3597 (l 2 b) (l 2 c2) (l 2 c1) (aux_sym_7748 (l 2 p) h2 (fun t : (_ × _) × _ => ((t.1.1, t.2), t.1.2)) aux_sym_6657 fun _ =>
    funext (by rintro ((_ | _) | _) <;> rfl))
  rw [aux_eq_lem_5506] at h3
  have c0 : aux_decl_368 ℂ α ≤ R := le_of_add_le_left (le_of_add_le_left c)
  obtain rfl : {v | aux_sym_5331 d g * aux_sym_5331 d v ∈ vanishingIdeal ℂ {x | S (a, x)}} = U := Set.ext e
  have r := ((wt _ _ _ (l 3 b) (l 3 c0) (l 3 c1) _ h3 () a v ⟨g, u.1, fun c' w => congrFun (u.2 c' w)⟩).2
    (((Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal ℂ {x | S (a, x)})).finite_subsets.countable.biUnion
      (t := fun 𝒮 _ => {v | aux_sym_10005 {v | aux_sym_5331 d v ∈ sInf 𝒮} i Z v ∧ ∀ c', aux_sym_10005 {v | aux_sym_5331 d v ∈ sInf 𝒮} i Z c' → ∀ j, c' j = v j}) fun _ _ =>
        Set.Subsingleton.countable fun x p y q => funext (q.2 x p.1)).mono fun v ⟨g, w⟩ => mem_biUnion (sep_subset _ (aux_sym_5331 d g ∉ ·)) (by
          simp only [aux_sym_139] at w; exact w))).1
  rw [aux_eq_lem_5506] at r
  exact aux_eq_lem_5506 1 5 R ▸ aux_sym_638.1 _ _ _ (l 5 b) (l 5 c0) (l 5 c1) a v (fun j => aux_sym_8505 (aux_le_lem_2368 5 R) (al j)) r (μ, ())
theorem aux_sym_407 (he : mvpolyMatrixSubmoduleDef_3) (fl : auxDef_9620) (aux_sym_638 : complexDef_149) (aux_sym_3597 : auxDef_12621) (wt : auxDef_5996) : auxDef_9569 := fun α σ _ _ R S a b c s h => by
  have K : ∀ x, R ≤ x → AuxNs106 ℂ x (ack 6 x) := fun x l σ μ ν _ _ M p q r => (he ℂ σ μ ν x M (b.trans l) p q r).1
  obtain ⟨f1, f2, -⟩ := fl R {z | aux_sym_1701 R z} b fun _ => id
  obtain ⟨𝒯, p1, p2, aux_sym_838⟩ : ∃ 𝒯 : Finset (MvPolynomial (AuxNs165.ι ℂ (α × (σ → ℂ))) ℂ), (∀ P, AuxNs30 R P → P ∈ 𝒯) ∧ (∀ P ∈ 𝒯, P.totalDegree ≤ R) ∧
      𝒯.card ≤ ack 6 R ^ (R + 1) ^ (aux_decl_368 ℂ α + Fintype.card σ) := ⟨((Fintype.piFinset fun _ => f1.toFinset).image
      (aux_sym_5331 (σ := AuxNs165.ι ℂ (α × (σ → ℂ))) R)).filter (·.totalDegree ≤ R),
    fun P u => Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, Fintype.mem_piFinset.2 fun _ => f1.mem_toFinset.2 (u.2 _), coeff_eq_of_mvpoly_lem_28 u.1⟩, u.1⟩,
      fun P u => (Finset.mem_filter.1 u).2, (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← ncard_eq_toFinset_card _ f1,
          ← card_eq_lem_87 (σ := σ), ← aux_eq_lem_3800]
        exact Nat.pow_le_pow_left f2 _))⟩
  obtain ⟨φ, aux_sym_1323, aux_sym_1492⟩ : ∃ φ : MvPolynomial (AuxNs165.ι ℂ (α × (σ → ℂ))) ℂ → MvPolynomial σ ℂ, (∀ P, (φ P).totalDegree ≤ P.totalDegree) ∧
      ∀ x P, aeval x (φ P) = ev (a, x) P := ⟨aeval (Sum.elim (fun i => C (AuxNs165.e a i)) fun t : σ × Unit => X t.1), mvpoly_aeval_le_lem_14 (by
    rintro (_ | _)
    exacts [(totalDegree_C _).trans_le zero_le_one, (totalDegree_X _).le]), fun x P => (comp_aeval_apply _ (aeval x) P).trans
      (congrArg (eval · P) (funext (by
        rintro (_ | _)
        exacts [aeval_C _ _, aeval_X _ _])))⟩
  unfold aux_sym_6058 at b
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ack 6 (E 5 R) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ack 6 (E 8 Y) := ⟨_, rfl⟩
  have aux_sym_3129 : E 5 R ≤ Y := hY ▸ (lt_ack_right 6 _).le
  have aux_sym_2778 : R ≤ Y := (aux_sym_7933 le_rfl).trans aux_sym_3129
  have aux_sym_3389 : E 8 Y ≤ B := hB ▸ (lt_ack_right 6 _).le
  have aux_sym_8407 : R ≤ B := aux_sym_2778.trans ((aux_sym_7933 le_rfl).trans aux_sym_3389)
  have e1 : E 2 R ≤ Y := (aux_le_lem_9938 le_rfl 3).trans aux_sym_3129
  have d1 : Y + E 2 R ≤ E 1 Y := aux_sym_9686 (j := 0) le_rfl e1
  replace aux_sym_838 : 𝒯.card ≤ E 3 Y := aux_sym_838.trans (aux_sym_3829 (aux_sym_7933 (hY ▸ ack_mono_right 6 (aux_sym_7933 le_rfl))) (aux_sym_3829 (aux_sym_9686 (j := 0) aux_sym_2778 (aux_sym_7933 (by omega)))
    (aux_sym_9686 (j := 0) (c.trans aux_sym_2778) (s.trans aux_sym_2778))))
  obtain ⟨n, q⟩ := aux_sym_299 (S := {x | S (a, x)}) (𝓕 := (𝒯 ×ˢ 𝒯).image fun t => φ t.1 - φ t.2) (d := R) (e := E 2 R) (N := E 6 Y) (fun x u x' v =>
    h () _ () _ (fun P Q p q => by simpa only [map_sub, aux_sym_1492, sub_eq_zero, auxDef_12410] using v _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product
      (p1 P p) (p1 Q q)))) u) (Finset.forall_mem_image.2 fun t u => mvpoly_le_lem_320 ((aux_sym_1323 _).trans (p2 _ (Finset.mem_product.1 u).1))
        ((aux_sym_1323 _).trans (p2 _ (Finset.mem_product.1 u).2))) (by omega) (hY ▸ K (E 5 R) (aux_sym_7933 le_rfl)) (hB ▸ K (E 8 Y) (aux_sym_7933 aux_sym_2778))
    (aux_sym_3829 (aux_sym_7933 le_rfl) (aux_sym_3829 (j := 0) (aux_sym_7933 (by omega)) s)) (aux_lem_571 (aux_sym_3829 (aux_sym_7933 (by omega)) (Finset.card_image_le.trans
      ((Finset.card_product _ _).trans_le (aux_lem_571 aux_sym_838 aux_sym_838)))) (aux_sym_7933 e1)) (aux_sym_7933 s) (aux_lem_571 (aux_le_lem_9938 le_rfl 2) (aux_sym_9686 (aux_sym_9686 le_rfl le_rfl) (aux_le_lem_9938 le_rfl 1)))
    (aux_sym_7933 (s.trans aux_sym_2778)) (aux_le_lem_9938 (aux_lem_571 (aux_sym_7933 (s.trans aux_sym_2778)) d1) 6) (aux_sym_9686 (aux_lem_571 le_rfl (aux_le_lem_9938 (aux_sym_3829 (aux_sym_9686 d1 (aux_sym_7933 (by omega))) (aux_sym_7933 (s.trans aux_sym_2778))) 3))
      (aux_sym_7933 (by omega))) ((aux_le_lem_9938 d1 7).trans aux_sym_3389) ((aux_le_lem_9938 (aux_lem_571 le_rfl (aux_le_lem_9938 d1 5)) 1).trans aux_sym_3389)
  have t : E 4 B ≤ A 3 R := hB ▸ (aux_le_lem_7292 4 _).trans (ack_mono_right 6 ((aux_sym_9686 le_rfl (aux_sym_7933 (by omega))).trans (hY ▸ (aux_le_lem_7292 9 _).trans
    (ack_mono_right 6 ((aux_sym_9686 le_rfl (aux_sym_7933 (by omega))).trans (aux_sym_5133 (by omega)))))))
  have aux_sym_8421 : B ≤ A 4 R := ((aux_sym_7933 le_rfl).trans t).trans (aux_eq_lem_5506 1 3 R ▸ aux_le_lem_2368 1 _)
  refine ⟨n.trans (((aux_le_lem_9938 le_rfl 2).trans aux_sym_3389).trans aux_sym_8421), fun p u => ⟨((q p u).1.trans_le (aux_le_lem_6769 le_rfl aux_sym_8421)).antisymm aux_lem_99, fun al =>
    ((le_of_mvpoly_ideal_lem_12 (q p u).1 (aux_decl_358 _)).trans (Ideal.span_mono ?_)).antisymm (Ideal.span_le.2 fun _ => And.left)⟩⟩
  rintro _ ⟨v, ⟨i, Z, w⟩, rfl⟩
  obtain ⟨g, g1, g2⟩ := (q p u).2
  have k : Fintype.card (σ → Fin (B + 1)) ≤ E 2 B := by
    rw [Fintype.card_fun, Fintype.card_fin]; exact aux_sym_3829 (aux_sym_9686 (j := 0) le_rfl (aux_sym_7933 (by omega))) (aux_sym_7933 (s.trans aux_sym_8407))
  have m := (aux_le_lem_9938 (aux_sym_9686 (aux_sym_7933 (show 1 ≤ B by omega)) (aux_lem_571 (j := 0) (s.trans aux_sym_8407) le_rfl)) 2).trans t
  have := small aux_sym_3597 wt aux_sym_638 (b.trans (aux_le_lem_2368 3 R)) (aux_lem_23951 (aux_le_lem_2368 3 R) h) (s.trans (aux_le_lem_2368 3 R)) ((aux_sym_9686 (aux_sym_9686 (aux_sym_7933 (c.trans aux_sym_8407)) k) (aux_le_lem_9938 k 1)).trans t) m
    (fun j => aux_sym_8505 (aux_le_lem_2368 3 R) (al j)) _ (fun v => by rw [coeff_eq_of_mvpoly_lem_28 g1]; exact g2 _) w
  rw [aux_eq_lem_5506] at this
  replace m := m.trans (aux_eq_lem_5506 6 3 R ▸ aux_le_lem_2368 6 _)
  exact ⟨w.1.1, (mvpoly_card_le_lem v).trans (le_of_add_le_right m), fun n => (coeff_eq_zero_lem_20 v n).elim (fun ⟨μ, e⟩ => e ▸ (coeff_eq_lem_177 v μ).symm ▸ this μ)
    fun z => z.2.symm ▸ (mvpoly_lem_195 (le_of_add_le_left m)).2 n⟩

end aux_sym_4729.K.AuxNs3201
