import Proofs.MvPolynomial.MvpolyPrimeLe

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs793
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10058
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxStruct29
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : AuxStruct29 p α β κ)

private abbrev aux_sym_1281 : Option α → WittVector p D.Field := fun o => o.elim D.wittDef_26 D.aux_sym_10398

private theorem aux_lem_456 (b : ℝ) : D.aux_decl_369 b = submoduleDef_114 p (aux_sym_7932 p) D.n (aux_sym_1281 D) b := rfl

theorem aux_le_lem_24 {a b : ℝ} (h : a ≤ b) : D.aux_decl_369 a ≤ D.aux_decl_369 b :=
  (D.aux_sym_10562 p (aux_sym_7932 p) D.n (Option α) D.Field (aux_sym_1281 D)).1 h

theorem aux_mem_lem_2571 : (1 : D.Field) ∈ D.aux_decl_369 0 :=
  (D.aux_sym_10562 p (aux_sym_7932 p) D.n (Option α) D.Field (aux_sym_1281 D)).2.1

theorem aux_le_lem_8420 (a b : ℝ) : D.aux_decl_369 a * D.aux_decl_369 b ≤ D.aux_decl_369 (a + b) :=
  Submodule.mul_le.2 fun y hy z hz => (D.aux_sym_10562 p (aux_sym_7932 p) D.n (Option α) D.Field (aux_sym_1281 D)).2.2.1 a b y z hy hz

section AuxNs1362
open aux_sym_5167.V.aux_sym_280 (AuxNs1362)
variable {η S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S] {x : η → WittVector p S}

private theorem of_witt_lem_16 {c c' : ℝ} {a : WittVector p S} (h : AuxNs1362 p (aux_sym_7932 p) D.n x c a) (hc : c ≤ c') :
    AuxNs1362 p (aux_sym_7932 p) D.n x c' a := fun j hj =>
  (D.aux_sym_10562 p (aux_sym_7932 p) D.n η S x).1 (by gcongr) (h j hj)

private theorem witt_alg_hom_lem_6 (w : WittVector p (aux_sym_7932 p)) :
    AuxNs1362 p (aux_sym_7932 p) D.n x 0 (WittVector.map (algebraMap (aux_sym_7932 p) S) w) := fun j _ => by
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one, zero_mul, zero_div]
  exact Submodule.smul_mem _ _ (D.aux_sym_10562 p (aux_sym_7932 p) D.n η S x).2.1

private theorem prod_mem_of_witt_finset_lem {σ : Type} (y : σ → WittVector p S) (hy : ∀ a, AuxNs1362 p (aux_sym_7932 p) D.n x 1 (y a))
    (m : σ → ℕ) (s : Finset σ) : AuxNs1362 p (aux_sym_7932 p) D.n x (∑ i ∈ s, m i : ℕ) (∏ i ∈ s, y i ^ m i) := by
  classical
  have L := D.aux_sym_10562 p (aux_sym_7932 p) D.n η S x
  induction s using Finset.induction_on with
  | empty => simpa using L.2.2.2.2.1 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine L.2.2.2.2.2.2.1 _ _ _ _ ?_ ih
    clear ih
    induction m i with
    | zero => simpa using L.2.2.2.2.1 1
    | succ e he =>
      rw [pow_succ]
      exact L.2.2.2.2.2.2.1 e 1 _ _ he (by exact_mod_cast hy i)

private theorem of_witt_mvpoly_lem {σ : Type} [Fintype σ] (y : σ → WittVector p S)
    (hy : ∀ a, AuxNs1362 p (aux_sym_7932 p) D.n x 1 (y a)) {M : ℕ} (P : MvPolynomial σ (AuxNs265 p)) (hP : P.totalDegree ≤ M) :
    AuxNs1362 p (aux_sym_7932 p) D.n x M (wittMvpolyRingHomDef p (aux_sym_7932 p) y P) := by
  have L := D.aux_sym_10562 p (aux_sym_7932 p) D.n η S x
  rw [wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_eq']
  refine Finset.sum_induction _ (AuxNs1362 p (aux_sym_7932 p) D.n x M) (fun a b ha hb => (L.2.2.2.2.2.1 M a b ha hb).1)
    (of_witt_lem_16 D (by simpa using L.2.2.2.2.1 0) (Nat.cast_nonneg M)) fun d hd => ?_
  have aux_sym_8921 : (∑ i, d i : ℕ) ≤ M := by
    have := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hP
  have := L.2.2.2.2.2.2.1 0 _ _ _ (by exact_mod_cast witt_alg_hom_lem_6 D (P.coeff d)) (prod_mem_of_witt_finset_lem D y hy d Finset.univ)
  exact of_witt_lem_16 D this (by exact_mod_cast (zero_add _).le.trans aux_sym_8921)

end AuxNs1362

open aux_sym_5167.V.aux_sym_280 (AuxNs1362) in
theorem aux_sym_7800 {b : ℕ} {A : AuxNs536 (aux_sym_7932 p) D.n (α ⊕ β)} (hA : A ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 b) :
    D.algHomDef_22 A ∈ D.aux_decl_369 ((D.N + 1) * b : ℕ) := by
  have L := D.aux_sym_10562 p (aux_sym_7932 p) D.n (Option α) D.Field (aux_sym_1281 D)
  have h_step_31574 : ∀ a, AuxNs1362 p (aux_sym_7932 p) D.n (aux_sym_1281 D) 1 (D.aux_sym_10398 a) := fun a => L.2.2.2.1 (some a)
  have aux_sym_2202 : ∀ l, AuxNs1362 p (aux_sym_7932 p) D.n (aux_sym_1281 D) (D.N + 1 : ℕ) (D.aux_sym_296 l) := by
    rintro (a | l)
    · exact of_witt_lem_16 D (h_step_31574 a) (by exact_mod_cast Nat.le_add_left 1 D.N)
    · have h := L.2.2.2.2.2.2.1 1 D.N _ _ (by exact_mod_cast L.2.2.2.1 none)
        (of_witt_mvpoly_lem D D.aux_sym_10398 h_step_31574 (D.num l) (D.num_le l))
      rw [add_comm] at h
      exact h
  have h := L.2.2.2.2.2.2.2 (α ⊕ β) D.aux_sym_296 (D.N + 1) b aux_sym_2202 (Submodule.mem_map_of_mem hA)
  rw [aux_lem_456, Nat.cast_mul]
  exact h

open aux_sym_5167.V.aux_sym_280 (AuxNs1362) in
theorem aux_le_lem_990 : D.aux_decl_31 ≤ D.aux_decl_369 (D.N * D.k : ℕ) := by
  have L := D.aux_sym_10562 p (aux_sym_7932 p) D.n (Option α) D.Field (aux_sym_1281 D)
  have hr : ∀ i, AuxNs1362 p (aux_sym_7932 p) D.n (aux_sym_1281 D) D.N (wittMvpolyRingHomDef p (aux_sym_7932 p) D.aux_sym_10398 (D.ρ i)) := fun i =>
    of_witt_mvpoly_lem D D.aux_sym_10398 (fun a => L.2.2.2.1 (some a)) (D.ρ i) (D.fld_1432 i)
  refine (Submodule.map_mono inf_le_right).trans ?_
  rw [aux_lem_456]
  push_cast
  exact L.2.2.2.2.2.2.2 κ _ D.N D.k hr

private theorem aux_eq_lem_16167 {ι S S' : Type} [CommRing S] [Algebra (aux_sym_7932 p) S] [CommRing S'] [Algebra (aux_sym_7932 p) S']
    (f : S →ₐ[aux_sym_7932 p] S') (z : aux_sym_3628 p ι S) (Q : AuxNs536 (aux_sym_7932 p) D.n ι) :
    f (ev (aux_sym_7932 p) _ z Q) = ev (aux_sym_7932 p) _ (fun l => WittVector.map f.toRingHom (z l)) Q := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [WittVector.map_coeff]

private theorem witt_of_mvpoly_alg_hom_lem {σ S S' : Type} [CommRing S] [Algebra (aux_sym_7932 p) S] [CommRing S'] [Algebra (aux_sym_7932 p) S']
    (f : S →ₐ[aux_sym_7932 p] S') (z : σ → WittVector p S) (P : MvPolynomial σ (AuxNs265 p)) :
    WittVector.map f.toRingHom (wittMvpolyRingHomDef p (aux_sym_7932 p) z P) =
      wittMvpolyRingHomDef p (aux_sym_7932 p) (fun a => WittVector.map f.toRingHom (z a)) P := by
  unfold wittMvpolyRingHomDef
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  refine RingHom.ext fun w => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

open aux_sym_5167.V.aux_sym_280 (AuxNs1362) in
theorem aux_lem_4896 {y : D.Field} (hy : y ∈ D.aux_decl_31) (hk : D.k ≤ D.k') :
    ∃ Z : AuxNs536 (aux_sym_7932 p) D.n α, Z ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (D.N * D.k : ℕ) ∧ algebraMap _ D.Field Z = y ∧
      D.aux_sym_8958 Z ∈ D.submoduleDef_32 := by
  obtain ⟨G, hG, rfl⟩ := hy
  set r : aux_sym_3628 p κ (AuxNs536 (aux_sym_7932 p) D.n α) := fun i => wittMvpolyRingHomDef p (aux_sym_7932 p) (aux_sym_3790 p _ (aux_sym_7932 p)) (D.ρ i) with hr
  refine ⟨ev (aux_sym_7932 p) _ r G, ?_, ?_, ?_⟩
  · have L := D.aux_sym_10562 p (aux_sym_7932 p) D.n α (AuxNs536 (aux_sym_7932 p) D.n α) (aux_sym_3790 p _ (aux_sym_7932 p))
    have aux_sym_7472 : ∀ i, AuxNs1362 p (aux_sym_7932 p) D.n (aux_sym_3790 p _ (aux_sym_7932 p)) D.N (r i) := fun i =>
      of_witt_mvpoly_lem D _ (fun a => L.2.2.2.1 a) (D.ρ i) (D.fld_1432 i)
    obtain ⟨Z, aux_sym_5944, he⟩ := L.2.2.2.2.2.2.2 κ r D.N D.k aux_sym_7472 (Submodule.mem_map_of_mem hG.2)
    have aux_sym_7719 : ev (aux_sym_7932 p) _ r G = Z := by simpa [aux_eq_lem_5603] using he.symm
    rw [aux_sym_7719, Nat.cast_mul]
    exact aux_sym_5944
  · have h := aux_eq_lem_16167 D (IsScalarTower.toAlgHom (aux_sym_7932 p) (AuxNs536 (aux_sym_7932 p) D.n α) D.Field) r G
    rw [IsScalarTower.coe_toAlgHom'] at h
    rw [h]
    show ev (aux_sym_7932 p) _ _ G = ev (aux_sym_7932 p) _ (fun i => wittMvpolyRingHomDef p (aux_sym_7932 p) D.aux_sym_10398 (D.ρ i)) G
    congr 2
    funext i
    exact witt_of_mvpoly_alg_hom_lem _ _ (D.ρ i)
  · have hinj : Function.Injective fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool) := fun a b h => by
      simpa using h
    have h_step_21209 : Function.Injective fun i : κ => (some (Sum.inr i) : Option (β ⊕ κ)) := fun a b h => by
      simpa using h
    have h_step_12015 : ∀ i, aux_sym_5167.aux_sym_10678.Core.AuxNs4661 D.n (WittVector.map (pull p (aux_sym_7932 p) D.n fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)).toRingHom
        (r i)) (D.aux_sym_359 (some (.inr i))) := fun i j _ => by
      congr 1
      simp only [hr, aux_sym_359, mvpolyOptionDef_24, wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_rename, MvPolynomial.algebraMap_eq]
      exact aux_sym_5167.V.aux_sym_309.AuxNs3557.witt_eval_of_mvpoly_lem D.n _ id (D.ρ i)
    have h := (D.aux_sym_6574 _ hinj).2.2.2.2 _ r D.aux_sym_359 D.k h_step_21209 h_step_12015
    exact aux_sym_5167.aux_sym_10678.AuxNs2143.aux_le_lem_3350 hk _ (h (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hG)))

end AuxStruct29
end aux_sym_5167.AuxNs1036.AuxNs793
