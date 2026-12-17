import Proofs.IntermediateField.IntermediateFieldMvpolyLinearMap5

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]

theorem AuxNs6750.over {t : Ω} {b : aux_sym_3292 L t} {V : ValuationSubring K} (h : AuxNs6750 b.1 V) : Over L Ω V := fun c => by
  apply h
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

theorem aux_lem_4204 : Over L Ω (⊤ : ValuationSubring K) := fun _ => ValuationSubring.mem_top _

theorem aux_sym_6166.mul {S T : Finset F} (h : aux_sym_6166 S) (h' : aux_sym_6166 T) : aux_sym_6166 (S * T) :=
  let ⟨s, hs, h0⟩ := h
  let ⟨s', hs', h_step_51736⟩ := h'
  ⟨s * s', Finset.mul_mem_mul hs hs', mul_ne_zero h0 h_step_51736⟩

theorem finset_lem_62 : aux_sym_6166 (1 : Finset F) := ⟨1, Finset.one_mem_one, one_ne_zero⟩

theorem finset_lem_56 (u : F) : aux_sym_6166 ({1, u} : Finset F) := ⟨1, by simp, one_ne_zero⟩

theorem aux_sym_6166.pow {S : Finset F} (h : aux_sym_6166 S) (n : ℕ) : aux_sym_6166 (S ^ n) := by
  induction n with
  | zero => simpa using finset_lem_62
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem aux_sym_6166.aux_decl_100 {ι : Type} (s : Finset ι) {S : ι → Finset F} (h : ∀ i ∈ s, aux_sym_6166 (S i)) : aux_sym_6166 (∏ i ∈ s, S i) :=
  Finset.prod_induction _ _ (fun _ _ => aux_sym_6166.mul) finset_lem_62 h

theorem aux_sym_6166.aux_sym_82 {S : Finset F} (h : aux_sym_6166 S) : (fun s : S => (s : F)) ≠ 0 :=
  let ⟨s, hs, h0⟩ := h
  Function.ne_iff.mpr ⟨⟨s, hs⟩, h0⟩

section Mem

variable {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] {V : ValuationSubring K}
  {γ γ' : V.ValueGroup} {G G' : Set W} {w : W}

theorem aux_mem_lem_1466 {c : K} {g : W} (hg : g ∈ G) (hc : V.valuation c ≤ γ) : c • g ∈ aux_sym_208 V γ G :=
  AddSubgroup.subset_closure ⟨c, g, hg, hc, rfl⟩

theorem aux_mem_lem_122 {g : W} (hg : g ∈ G) : g ∈ aux_sym_208 V 1 G := by
  simpa using aux_mem_lem_1466 (V := V) (γ := 1) (c := 1) hg (by simp)

theorem aux_le_lem_9432 {H : AddSubgroup W} (h : ∀ c : K, ∀ g ∈ G, V.valuation c ≤ γ → c • g ∈ H) : aux_sym_208 V γ G ≤ H :=
  (AddSubgroup.closure_le _).mpr fun _ ⟨c, g, hg, hc, e⟩ => e ▸ h c g hg hc

theorem aux_le_lem_8642 (h : γ ≤ γ') (hG : G ⊆ G') : aux_sym_208 V γ G ≤ aux_sym_208 V γ' G' :=
  aux_le_lem_9432 fun _ _ hg hc => aux_mem_lem_1466 (hG hg) (hc.trans h)

theorem aux_lem_607 (a : K) (ha : V.valuation a * γ ≤ γ') (h : w ∈ aux_sym_208 V γ G) : a • w ∈ aux_sym_208 V γ' G :=
  aux_le_lem_9432 (H := (aux_sym_208 V γ' G).comap (DistribSMul.toAddMonoidHom W a)) (fun c g hg hc => by
    change a • c • g ∈ aux_sym_208 V γ' G
    rw [smul_smul]
    exact aux_mem_lem_1466 hg (by rw [map_mul]; exact (mul_le_mul' le_rfl hc).trans ha)) h

theorem aux_le_lem_9776 (hG : ∀ g ∈ G, g ∈ aux_sym_208 V γ' G') : aux_sym_208 V γ G ≤ aux_sym_208 V (γ * γ') G' :=
  aux_le_lem_9432 fun c g hg hc => aux_lem_607 c (mul_le_mul' hc le_rfl) (hG g hg)

theorem aux_sym_206 (f : W →ₗ[K] W') (h : w ∈ aux_sym_208 V γ G) : f w ∈ aux_sym_208 V γ (f '' G) :=
  aux_le_lem_9432 (H := (aux_sym_208 V γ (f '' G)).comap f.toAddMonoidHom) (fun c g hg hc => by
    change f (c • g) ∈ aux_sym_208 V γ (f '' G)
    rw [map_smul]
    exact aux_mem_lem_1466 ⟨g, hg, rfl⟩ hc) h

theorem aux_lem_384 (f : W →ₗ[K] W') {z : W'} (h : z ∈ aux_sym_208 V γ (f '' G)) : ∃ w ∈ aux_sym_208 V γ G, f w = z :=
  aux_le_lem_9432 (H := (aux_sym_208 V γ G).map f.toAddMonoidHom) (fun c _ hg hc => by
    obtain ⟨g, hg, rfl⟩ := hg
    exact ⟨c • g, aux_mem_lem_1466 hg hc, by simp⟩) h

theorem aux_sym_143 (h : w ∈ aux_sym_208 V γ G) : w ∈ Submodule.span K G :=
  aux_le_lem_9432 (H := (Submodule.span K G).toAddSubgroup) (fun c _ hg _ => Submodule.smul_mem _ c (Submodule.subset_span hg)) h

theorem aux_le_lem_72 {S : Set K} {a : K} (hS : ∀ s ∈ S, V.valuation s ≤ γ') (h : a ∈ aux_sym_208 V γ S) :
    V.valuation a ≤ γ * γ' := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨c, g, hg, hc, rfl⟩ := h
    rw [smul_eq_mul, map_mul]
    exact mul_le_mul' hc (hS g hg)
  | zero => simp
  | add _ _ _ _ h h' => exact V.valuation.map_add_le h h'
  | neg _ _ h => rwa [Valuation.map_neg]

theorem aux_iff_lem_47 {G : Finset W} : w ∈ aux_sym_208 V γ (G : Set W) ↔
    ∃ c : W → K, (∀ g ∈ G, V.valuation (c g) ≤ γ) ∧ w = ∑ g ∈ G, c g • g := by
  refine ⟨fun h => ?_, fun ⟨c, hc, e⟩ => e ▸ sum_mem fun g hg => aux_mem_lem_1466 hg (hc g hg)⟩
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨c, g, hg, hc, rfl⟩ := h
    refine ⟨fun z => if z = g then c else 0, fun z _ => ?_, ?_⟩
    · by_cases h : z = g <;> simp [h, hc]
    · simp [ite_smul, Finset.mem_coe.mp hg]
  | zero => exact ⟨0, by simp, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨c, hc, rfl⟩ := h
    obtain ⟨c', hc', rfl⟩ := h'
    exact ⟨c + c', fun g hg => V.valuation.map_add_le (hc g hg) (hc' g hg), by
      simp [add_smul, Finset.sum_add_distrib]⟩
  | neg _ _ h =>
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨-c, fun g hg => by simpa using hc g hg, by simp⟩

theorem iff_of_finset_lem_33 {G : Finset W} : w ∈ aux_sym_5846 G V ↔ w ∈ aux_sym_208 V 1 (G : Set W) := by
  refine ⟨fun h => ?_, fun h => aux_le_lem_9432 (H := (aux_sym_5846 G V).toAddSubgroup) (fun c g hg hc => ?_) h⟩
  · induction h using Submodule.span_induction with
    | mem g hg => exact aux_mem_lem_122 hg
    | zero => exact zero_mem _
    | add _ _ _ _ h h' => exact add_mem h h'
    | smul a _ _ h => exact aux_lem_607 (a : K) (by simp) h
  · exact (aux_sym_5846 G V).smul_mem ⟨c, (V.valuation_le_one_iff c).mp hc⟩ (Submodule.subset_span hg)

theorem aux_mem_lem_17 {A : Type} [CommRing A] [Algebra K A] {G G' : Set A} {a a' : A} (h : a ∈ aux_sym_208 V γ G)
    (h' : a' ∈ aux_sym_208 V γ' G') : a * a' ∈ aux_sym_208 V (γ * γ') (G * G') := by
  refine aux_le_lem_9432 (H := (aux_sym_208 V (γ * γ') (G * G')).comap (AddMonoidHom.mulRight a')) (fun c g hg hc => ?_) h
  change c • g * a' ∈ aux_sym_208 V (γ * γ') (G * G')
  rw [smul_mul_assoc]
  refine aux_lem_607 c (mul_le_mul' hc le_rfl) (aux_le_lem_8642 le_rfl ?_ (aux_sym_206 (LinearMap.mulLeft K g) h'))
  rintro _ ⟨g', hg', rfl⟩
  exact Set.mul_mem_mul hg hg'

end Mem

variable [Algebra F K]

theorem aux_sym_6166.aux_decl_375 {S : Finset F} (h : aux_sym_6166 S) : (algebraMap F K ∘ fun s : S => (s : F)) ≠ 0 :=
  let ⟨s, hs, h0⟩ := h
  Function.ne_iff.mpr ⟨⟨s, hs⟩, by simpa using h0⟩

theorem aux_sym_6194 : listSumDef_10 K ([] : List F) = 0 := rfl

theorem eq_of_list_lem_84 (u : F) (l : List F) : listSumDef_10 K (u :: l) = aux_decl_224 K {1, u} + listSumDef_10 K l := rfl

theorem eq_of_list_lem_118 (l l' : List F) : listSumDef_10 K (l ++ l') = listSumDef_10 K l + listSumDef_10 K l' := by simp [listSumDef_10]

theorem aux_eq_lem_11809 {σ : Type} [Fintype σ] (M : σ → AuxNs190 K) (α β : σ →₀ ℕ) : mono M (α + β) = mono M α + mono M β := by
  simp [mono, add_smul, Finset.sum_add_distrib]

theorem aux_lem_31755 {σ : Type} [Fintype σ] (M : σ → AuxNs190 K) (i : σ) : mono M (Finsupp.single i 1) = M i := by
  simp [mono, Finsupp.single_apply, ite_smul]

theorem sum_eq_lem_754 {σ : Type} [Fintype σ] (M : σ → AuxNs190 K) (E : AuxNs190 K) (α : σ →₀ ℕ) :
    mono (fun i => M i + E) α = mono M α + ((∑ i, α i : ℕ) : ℚ) • E := by
  simp [mono, Finset.sum_add_distrib, Finset.sum_smul]

variable {t : Ω} {x : K} {B : AuxNs190 K →ₗ[ℚ] AuxNs190 K →ₗ[ℚ] ℝ}

theorem le_of_finset_lem_93 (hB : AlgHomFinsuppStruct L t x B) {S : Finset F} (h : aux_sym_6166 S) {D : AuxNs190 K} (hD : aux_sym_7037 L Ω D) : 0 ≤ B (aux_decl_224 K S) D := by
  obtain ⟨T, -, e⟩ := aux_lem_29859 (h.aux_decl_375 (K := K))
  rw [aux_decl_224, e]
  exact hB.aux_sym_3640 T D hD

variable [IsAlgClosed K]

theorem alg_hom_eq_of_finset_lem_3 {S : Finset F} (h : aux_sym_6166 S) (V : ValuationSubring K) :
    aux_decl_53 (aux_decl_224 K S) V = S.sup fun s => V.valuation (algebraMap F K s) := by
  rw [aux_decl_224, finset_eq_lem_95 h.aux_decl_375]
  exact Finset.sup_attach S fun s => V.valuation (algebraMap F K s)

theorem alg_hom_le_of_finset_lem {S : Finset F} (h : aux_sym_6166 S) (V : ValuationSubring K) {s : F} (hs : s ∈ S) :
    V.valuation (algebraMap F K s) ≤ aux_decl_53 (aux_decl_224 K S) V :=
  alg_hom_eq_of_finset_lem_3 h V ▸ Finset.le_sup (f := fun s => V.valuation (algebraMap F K s)) hs

theorem alg_hom_eq_of_finset_lem_5 {S : Finset F} (h : aux_sym_6166 S) (V : ValuationSubring K) :
    ∃ s ∈ S, V.valuation (algebraMap F K s) = aux_decl_53 (aux_decl_224 K S) V := by
  obtain ⟨s, hs, e⟩ := Finset.exists_mem_eq_sup S ⟨_, h.choose_spec.1⟩ fun s => V.valuation (algebraMap F K s)
  exact ⟨s, hs, by rw [alg_hom_eq_of_finset_lem_3 h, e]⟩

theorem alg_hom_eq_lem_222 (u : F) (V : ValuationSubring K) : aux_decl_53 (aux_decl_224 K {1, u}) V = max 1 (V.valuation (algebraMap F K u)) := by
  simp [alg_hom_eq_of_finset_lem_3 (finset_lem_56 u)]

theorem alg_hom_lem_127 (t : Ω) (V : ValuationSubring K) : aux_decl_53 (aux_sym_347 K t) V = max 1 (V.valuation (algebraMap Ω K t)) := by
  rw [aux_sym_347, finset_eq_lem_95 (Function.ne_iff.mpr ⟨0, by simp⟩)]
  simp [Fin.univ_succ]

theorem finset_eq_lem_72 (V : ValuationSubring K) : aux_decl_53 (aux_decl_224 K (1 : Finset F)) V = 1 := by
  obtain ⟨s, hs, e⟩ := alg_hom_eq_of_finset_lem_5 (K := K) (finset_lem_62 (F := F)) V
  rw [← e, Finset.mem_one.mp hs]; simp

theorem eq_of_finset_lem_273 {S T : Finset F} (h : aux_sym_6166 S) (h' : aux_sym_6166 T) (V : ValuationSubring K) :
    aux_decl_53 (aux_decl_224 K (S * T)) V = aux_decl_53 (aux_decl_224 K S) V * aux_decl_53 (aux_decl_224 K T) V := by
  apply le_antisymm
  · obtain ⟨s, hs, e⟩ := alg_hom_eq_of_finset_lem_5 (K := K) (h.mul h') V
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hs
    rw [← e, map_mul, map_mul]
    exact mul_le_mul' (alg_hom_le_of_finset_lem h V ha) (alg_hom_le_of_finset_lem h' V hb)
  · obtain ⟨a, ha, e⟩ := alg_hom_eq_of_finset_lem_5 (K := K) h V
    obtain ⟨b, hb, e'⟩ := alg_hom_eq_of_finset_lem_5 (K := K) h' V
    rw [← e, ← e', ← map_mul, ← map_mul]
    exact alg_hom_le_of_finset_lem (h.mul h') V (Finset.mul_mem_mul ha hb)

theorem eq_of_finset_lem_41 {S : Finset F} (h : aux_sym_6166 S) (n : ℕ) (V : ValuationSubring K) :
    aux_decl_53 (aux_decl_224 K (S ^ n)) V = aux_decl_53 (aux_decl_224 K S) V ^ n := by
  induction n with
  | zero => simp [finset_eq_lem_72]
  | succ n ih => rw [pow_succ, eq_of_finset_lem_273 (h.pow n) h, ih, pow_succ]

theorem prod_eq_of_finset_lem_10 {ι : Type} (s : Finset ι) {S : ι → Finset F} (h : ∀ i ∈ s, aux_sym_6166 (S i)) (V : ValuationSubring K) :
    aux_decl_53 (aux_decl_224 K (∏ i ∈ s, S i)) V = ∏ i ∈ s, aux_decl_53 (aux_decl_224 K (S i)) V := by
  induction s using Finset.induction_on with
  | empty => simp [finset_eq_lem_72]
  | insert i s hi ih =>
    have h' : ∀ j ∈ s, aux_sym_6166 (S j) := fun j hj => h j (by simp [hj])
    rw [Finset.prod_insert hi, Finset.prod_insert hi, eq_of_finset_lem_273 (h i (by simp)) (aux_sym_6166.aux_decl_100 s h'), ih h']

theorem aux_lem_3653 {J : Type} [Fintype J] {S : J → Finset F} (h : ∀ j, aux_sym_6166 (S j)) (α : J →₀ ℕ) :
    aux_sym_7859 L Ω (mono (fun j => aux_decl_224 K (S j)) α) (aux_decl_224 K (∏ j, S j ^ α j)) := fun V _ => by
  rw [aux_lem_21235, prod_eq_of_finset_lem_10 _ fun j _ => (h j).pow _]
  exact Finset.prod_congr rfl fun j _ => (eq_of_finset_lem_41 (h j) _ V).symm

theorem of_finset_lem_227 {S : Finset F} (h : aux_sym_6166 S) : aux_sym_7037 L Ω (aux_decl_224 K S) :=
  let ⟨s, hs, h0⟩ := h
  aux_iff_lem_1130.mpr ⟨algebraMap F K s, by simpa using h0, fun V _ => alg_hom_le_of_finset_lem h V hs⟩

theorem finset_exists_of_list_lem (l : List F) : ∃ S : Finset F, aux_sym_6166 S ∧ aux_sym_7859 L Ω (listSumDef_10 K l) (aux_decl_224 K S) := by
  induction l with
  | nil => exact ⟨1, finset_lem_62, fun V _ => by rw [aux_sym_6194, aux_eq_lem_6879, finset_eq_lem_72]⟩
  | cons u l ih =>
    obtain ⟨S, h, e⟩ := ih
    exact ⟨{1, u} * S, (finset_lem_56 u).mul h, fun V hV => by rw [eq_of_list_lem_84, aux_lem_32305, eq_of_finset_lem_273 (finset_lem_56 u) h, e V hV]⟩

omit [IsAlgClosed K] in
theorem AuxNs111.congr {N N' : AuxNs190 K} (h : AuxNs111 L Ω F N) (e : aux_sym_7859 L Ω N' N) : AuxNs111 L Ω F N' :=
  let ⟨S, T, a, b, c⟩ := h
  ⟨S, T, a, b, fun V hV => (e V hV).trans (c V hV)⟩

theorem of_finset_lem_265 {S : Finset F} (h : aux_sym_6166 S) : AuxNs111 L Ω F (aux_decl_224 K S) :=
  ⟨S, 1, h, finset_lem_62, fun V _ => by rw [aux_eq_lem_4440, finset_eq_lem_72, div_one]⟩

omit [IsAlgClosed K] in
theorem aux_lem_6018 : AuxNs111 L Ω F (0 : AuxNs190 K) := ⟨1, 1, finset_lem_62, finset_lem_62, fun V _ => by rw [sub_self]⟩

theorem AuxNs111.add {N N' : AuxNs190 K} (h : AuxNs111 L Ω F N) (h' : AuxNs111 L Ω F N') : AuxNs111 L Ω F (N + N') :=
  let ⟨S, T, a, b, c⟩ := h
  let ⟨S', T', a', b', c'⟩ := h'
  ⟨S * S', T * T', a.mul a', b.mul b', fun V hV => by
    rw [aux_lem_32305, c V hV, c' V hV, aux_eq_lem_4440, aux_eq_lem_4440, aux_eq_lem_4440, eq_of_finset_lem_273 a a', eq_of_finset_lem_273 b b', div_mul_div_comm]⟩

theorem AuxNs111.aux_sym_191 {N : AuxNs190 K} (h : AuxNs111 L Ω F N) : AuxNs111 L Ω F (-N) :=
  let ⟨S, T, a, b, c⟩ := h
  ⟨T, S, b, a, fun V hV => by rw [aux_eq_lem_3284, c V hV, aux_eq_lem_4440, aux_eq_lem_4440, inv_div]⟩

theorem AuxNs111.aux_sym_60 {N N' : AuxNs190 K} (h : AuxNs111 L Ω F N) (h' : AuxNs111 L Ω F N') : AuxNs111 L Ω F (N - N') := by
  simpa only [sub_eq_add_neg] using h.add h'.aux_sym_191

theorem AuxNs111.aux_lem_143 {N : AuxNs190 K} (h : AuxNs111 L Ω F N) (n : ℕ) : AuxNs111 L Ω F ((n : ℚ) • N) := by
  induction n with
  | zero => simpa using aux_lem_6018
  | succ n ih => rw [Nat.cast_succ, add_smul, one_smul]; exact ih.add h

theorem AuxNs111.mono {σ : Type} [Fintype σ] {M : σ → AuxNs190 K} (h : ∀ i, AuxNs111 L Ω F (M i)) (α : σ →₀ ℕ) :
    AuxNs111 L Ω F (mono M α) :=
  Finset.sum_induction _ _ (fun _ _ => AuxNs111.add) aux_lem_6018 fun i _ => (h i).aux_lem_143 _

theorem of_list_lem_31 (l : List F) : AuxNs111 L Ω F (listSumDef_10 K l) :=
  let ⟨_, h, e⟩ := finset_exists_of_list_lem (L := L) (Ω := Ω) (K := K) l
  (of_finset_lem_265 h).congr e

theorem of_list_lem_27 (l : List F) : aux_sym_7037 L Ω (listSumDef_10 K l) :=
  let ⟨_, h, e⟩ := finset_exists_of_list_lem (L := L) (Ω := Ω) (K := K) l
  e.aux_sym_378.aux_sym_2994 (of_finset_lem_227 h)

variable [Algebra Ω F] [IsScalarTower Ω F K] {y : F}

omit [IsAlgClosed K] in
theorem of_alg_hom_lem_141 (hx : AuxNs311 Ω x) (hy : algebraMap F K y = x) : AuxNs2755 Ω [y] := fun u hu c e => by
  rw [List.mem_singleton.mp hu] at e
  apply hx.trans
  rw [← hy, e, ← IsScalarTower.algebraMap_apply]
  exact isAlgebraic_algebraMap c

omit [IsAlgClosed K] in
theorem aux_lem_386 [AuxNs699 Ω F] (hc : AuxNs2638) (hx : AuxNs311 Ω x) (hy : algebraMap F K y = x) :
    (1 : ℝ) ≤ finrank Ω⟮y⟯ F := by
  have := (hc.aux_sym_5160 Ω F y (of_alg_hom_lem_141 hx hy y (by simp))).1
  exact_mod_cast Module.finrank_pos

omit [IsAlgClosed K] in
theorem aux_lem_13433 (N : AuxNs190 K) : aux_sym_223 Ω (aux_sym_215 F N) := fun V =>
  ⟨by simp [aux_sym_215], fun a ha b hb => by simpa [aux_sym_215] using V.valuation.map_add_le ha hb, fun c hc a ha => by
    simp only [aux_sym_215, Set.mem_setOf_eq, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr hc)).trans ha⟩

omit [IsScalarTower Ω F K] in
theorem aux_lem_2910 (N : AuxNs190 K) : AuxNs3 L Ω F (fun D => aux_sym_215 F (N + D)) fun _ : Unit => N where
  aux_sym_1626 D D' h V hV := by simp only [aux_sym_215, aux_lem_32305, h V hV]
  down D u V φ h h' := by
    simp only [aux_sym_215, Set.mem_setOf_eq, ← add_assoc, aux_lem_32305 (N + D), alg_hom_eq_lem_222, smul_eq_mul, map_mul] at h h' ⊢
    rcases le_total (V.valuation (algebraMap F K u)) 1 with hu | hu
    · rwa [max_eq_left hu, mul_one] at h
    · rw [max_eq_right hu, mul_comm] at h'
      exact le_of_mul_le_mul_right h' (zero_lt_one.trans_le hu)
  up D u V φ h ψ h' := by
    simp only [aux_sym_215, Set.mem_setOf_eq, ← add_assoc, aux_lem_32305 (N + D), alg_hom_eq_lem_222, smul_eq_mul, map_add] at h h' ⊢
    refine V.valuation.map_add_le (h.trans (le_mul_of_one_le_right' (le_max_left _ _))) ?_
    rw [map_mul, map_mul, mul_comm]
    exact mul_le_mul' h' (le_max_right _ _)
  aux_sym_6678 := ⟨inferInstance, fun _ => LinearMap.id, fun _ _ _ _ h => ⟨fun h => h (), fun _ _ => h⟩⟩

end aux_sym_5167.AuxNs6225.AuxNs4727
