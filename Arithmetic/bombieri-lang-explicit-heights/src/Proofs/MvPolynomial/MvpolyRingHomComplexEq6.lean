import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation77

noncomputable section

namespace aux_sym_5167.AuxNs5782

open MvPolynomial V.aux_sym_956 V.aux_sym_7037

namespace AuxNs1326

lemma aux_eq_lem_13763 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : ℕ → R) (p : AuxNs44) :
    φ (p.val x) = p.val (φ ∘ x) := by
  simp only [AuxNs44.val, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  obtain ⟨b, l⟩ := m
  cases b <;> simp [map_list_prod, List.map_map]

lemma list_lem_14 {R : Type} [Zero R] (n : ℕ) (y : ℕ → R) (j : ℕ) :
    aux_sym_357 (List.range n) y j = if j < n then y j else 0 := by
  by_cases h : j < n <;> simp [aux_sym_357, List.getD_eq_getElem?_getD, h]

lemma aux_lem_29110 {R : Type} [Zero R] (T : List ℕ) (y : ℕ → R) (j : ℕ) :
    aux_sym_357 T y j = if h : j < T.length then y (T.get ⟨j, h⟩) else 0 := by
  by_cases h : j < T.length <;> simp [aux_sym_357, List.getD_eq_getElem?_getD, h]

def aux_decl_80 (N : ℕ) (U : AuxNs44) : MvPolynomial (Fin N) ℤ := U.val fun j => if h : j < N then X ⟨j, h⟩ else 0

def ev (N : ℕ) (U : AuxNs44) (η : ℕ → ℂ) : ℂ := U.val (aux_sym_357 (List.range N) η)

lemma aeval_lem_67 {R : Type} [CommRing R] (n : ℕ) (w : Fin n → R) (U : AuxNs44) :
    aeval w (aux_decl_80 n U) = U.val fun j => if h : j < n then w ⟨j, h⟩ else 0 := by
  have := aux_eq_lem_13763 (aeval w).toRingHom (fun j => if h : j < n then (X ⟨j, h⟩ : MvPolynomial (Fin n) ℤ) else 0) U
  refine this.trans (congrArg (fun y => AuxNs44.val y U) (funext fun j => ?_))
  by_cases h : j < n <;> simp [h]

lemma mvpoly_list_eq_lem (n : ℕ) (U : AuxNs44) :
    rename Fin.val (aux_decl_80 n U) = U.val (aux_sym_357 (List.range n) (X : ℕ → MvPolynomial ℕ ℤ)) := by
  have := aux_eq_lem_13763 (rename (R := ℤ) (Fin.val : Fin n → ℕ)).toRingHom
    (fun j => if h : j < n then (X ⟨j, h⟩ : MvPolynomial (Fin n) ℤ) else 0) U
  refine this.trans (congrArg (fun y => AuxNs44.val y U) (funext fun j => ?_))
  by_cases h : j < n <;> simp [h, list_lem_14]

lemma aux_sym_4299 (N : ℕ) (U : AuxNs44) (η : ℕ → ℂ) : ev N U η = aeval (fun i : Fin N => η i) (aux_decl_80 N U) := by
  rw [aeval_lem_67]
  unfold ev
  congr 1
  funext j
  by_cases h : j < N <;> simp [h, list_lem_14]

lemma eq_zero_of_complex_lem_86 {N : ℕ} {η x : ℕ → ℂ} (h : AuxNs1162 N η x) (U : AuxNs44) (hU : ev N U η = 0) : ev N U x = 0 := by
  rw [aux_sym_4299] at hU ⊢; exact h _ hU

lemma aux_lem_25538 {N : ℕ} {a b c : ℕ → ℂ} (h₁ : AuxNs1162 N a b) (h₂ : AuxNs1162 N b c) : AuxNs1162 N a c :=
  fun f hf => h₂ f (h₁ f hf)

lemma aeval_eq_of_ring_hom_lem (σ : ℂ →+* ℂ) {N : ℕ} (w : Fin N → ℂ) (f : MvPolynomial (Fin N) ℤ) :
    σ (aeval w f) = aeval (σ ∘ w) f := by
  induction f using MvPolynomial.induction_on <;> simp_all

lemma of_ring_hom_complex_lem_30 {N : ℕ} {η x : ℕ → ℂ} (σ : ℂ →+* ℂ) (h : ∀ i < N, σ (η i) = x i) : AuxNs1162 N x η := by
  intro f hf
  have h' : (σ ∘ fun i : Fin N => η i) = fun i : Fin N => x i := funext fun i => h i i.2
  rw [← h', ← aeval_eq_of_ring_hom_lem] at hf
  exact σ.injective (hf.trans (map_zero σ).symm)

lemma eq_of_complex_list_lem_6 {T : List ℕ} {N : ℕ} (hT : ∀ i ∈ T, i < N) {η η' : ℕ → ℂ} (h : ∀ i < N, η i = η' i) :
    aux_sym_357 T η = aux_sym_357 T η' := by
  funext l; unfold aux_sym_357; congr 1; exact List.map_congr_left fun i hi => h i (hT i hi)

lemma of_list_lem_53 (c : AuxNs5881) {N : ℕ} {T : List ℕ} (hT : ∀ i ∈ T, i < N) {η η' : ℕ → ℂ}
    (h : ∀ i < N, η i = η' i) (aux_sym_6589 : c.AuxNs91 N T η) : c.AuxNs91 N T η' := by
  have h1 := eq_of_complex_list_lem_6 hT h
  have h2 := eq_of_complex_list_lem_6 (T := List.range N) (fun i hi => List.mem_range.1 hi) h
  have hc : c.aux_sym_271 N T η = c.aux_sym_271 N T η' := by funext j; unfold AuxNs5881.aux_sym_271; rw [h1, h2]
  have hs : c.AuxNs336 N T η = c.AuxNs336 N T η' := by funext l j; unfold AuxNs5881.AuxNs336; rw [hc, h1]
  have hf : c.aux_sym_198 N T η = c.aux_sym_198 N T η' := by funext i; unfold AuxNs5881.aux_sym_198; rw [hc]
  have hm : c.aux_sym_14 N T η = c.aux_sym_14 N T η' := by funext b I; unfold AuxNs5881.aux_sym_14; rw [hs, hc]
  unfold AuxNs5881.AuxNs91 at aux_sym_6589 ⊢
  rw [h1, hc, hf, hm] at aux_sym_6589
  obtain ⟨a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7⟩ := aux_sym_6589
  exact ⟨a1, a2, a3, aux_sym_6438, fun i hi => by rw [← h i hi]; exact aux_sym_6135 i hi, aux_sym_1912, a7⟩

lemma of_ring_hom_complex_lem_58 (hD : RingHomComplexComputableStruct) (hV : listDef_83) (c : AuxNs5881) {N : ℕ} {T : List ℕ}
    (hT : ∀ i ∈ T, i < N) {η x : ℕ → ℂ} (σ : ℂ →+* ℂ) (h : ∀ i < N, σ (η i) = x i) (aux_sym_6589 : c.AuxNs91 N T η) :
    c.AuxNs91 N T x :=
  of_list_lem_53 c hT h (hD.map hV.1.1 ((N, T), c) η σ aux_sym_6589)

lemma of_mvpoly_complex_lem_13 (hC : MvpolyMatrixDetStruct3) (hB : AuxNs3435) {s : ℕ} {T : List ℕ} {x : ℕ → ℂ} (D : AuxNs44)
    (hs : size D ≤ s) (h0 : D.val (aux_sym_357 (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0)
    (hz : D.val (aux_sym_357 T x) = 0) : AuxNs2918 s T x := by
  refine ⟨aux_decl_80 T.length D, fun hp => h0 ?_, (hB _ Unit _ _ _ 0).1 hs (hC.bounded D _ fun i => ?_), ?_⟩
  · rw [← mvpoly_list_eq_lem, hp, map_zero]
  · by_cases h : i < T.length
    · exact Or.inr ⟨⟨i, h⟩, by simp [h]⟩
    · exact Or.inl (by simp [h])
  · rw [aeval_lem_67]
    refine (congrArg (fun y => AuxNs44.val y D) (funext fun j => ?_)).trans hz
    rw [aux_lem_29110]

lemma list_mem_lem_4 {α β : Type} (S : List α) (p : α → β → Prop) (h : ∀ a ∈ S, ∃ b, p a b) :
    ∃ B : List β, (∀ b ∈ B, ∃ a ∈ S, p a b) ∧ ∀ a ∈ S, ∃ b ∈ B, p a b := by
  induction S with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a S ih =>
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨B, h1, h2⟩ := ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    refine ⟨b :: B, fun b' hb' => ?_, fun a' ha' => ?_⟩
    · rcases List.mem_cons.1 hb' with rfl | hb'
      · exact ⟨a, List.mem_cons_self .., hb⟩
      · obtain ⟨a', ha', h'⟩ := h1 b' hb'
        exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩
    · rcases List.mem_cons.1 ha' with rfl | ha'
      · exact ⟨b, List.mem_cons_self .., hb⟩
      · obtain ⟨b', hb', h'⟩ := h2 a' ha'
        exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

end AuxNs1326

end aux_sym_5167.AuxNs5782
