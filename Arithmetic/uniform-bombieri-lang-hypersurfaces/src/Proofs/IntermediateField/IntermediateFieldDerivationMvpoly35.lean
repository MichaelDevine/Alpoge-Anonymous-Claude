import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom5
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyNeZero11
import Proofs.IntermediateField.IntermediateFieldValuationDerivation13

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs2488
open Filter MvPolynomial Set IntermediateField GT

section
variable {k K L ν : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Finite ν] {ξ : ν → K}

theorem aux_sym_9430 (top : adjoin k (range ξ) = ⊤) : AuxNs15 k K := ⟨(finite_range ξ).toFinset, by rw [Finite.coe_toFinset]; exact top⟩

theorem aux_lem_24894 {S : Set L} (h : adjoin k S = ⊤) : Algebra.IsAlgebraic (adjoin k S) L :=
  ⟨fun z => isAlgebraic_algebraMap (⟨z, h.ge trivial⟩ : adjoin k S)⟩

theorem aux_sym_369 [CharZero k] (sub : aux_sym_9017.auxDef_6731) {η : ν → L} (t : adjoin k (range ξ) = ⊤) (t' : adjoin k (range η) = ⊤)
    (h : ∀ P : MvPolynomial ν k, aeval ξ P = 0 ↔ aeval η P = 0) (g : auxDef_13048 k K) : auxDef_13048 k L := by
  obtain ⟨j, rfl⟩ := hom t h
  exact sub k k L K j g (aux_sym_9430 t') (aux_lem_24894 (top_le_iff.1 (t'.ge.trans (adjoin.mono _ _ _ (range_comp_subset_range _ _)))))

omit [Finite ν] in
theorem aux_decl_809 (ξ : ν → K) (P : MvPolynomial ν k) :
    aeval (fun i => (⟨ξ i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (range ξ))) P = 0 ↔ aeval ξ P = 0 :=
  (aux_sym_3942 (adjoin k (range ξ)).val (fun i => ⟨ξ i, subset_adjoin k _ ⟨i, rfl⟩⟩) P).symm

theorem aux_sym_8834 [CharZero k] (sub : aux_sym_9017.auxDef_6731) (t : adjoin k (range ξ) = ⊤) : auxDef_13048 k (adjoin k (range ξ)) ↔ auxDef_13048 k K :=
  ⟨aux_sym_369 sub (aux_lem_30252 ξ) t (aux_decl_809 ξ), aux_sym_369 sub t (aux_lem_30252 ξ) fun P => (aux_decl_809 ξ P).symm⟩

def AuxStruct54 (S : Set (MvPolynomial ν k)) (g : Prop) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : ν → L), adjoin k (range ξ) = ⊤ ∧ aux_sym_11009 S ξ ∧ (auxDef_13048 k L ↔ g)

variable {S : Set (MvPolynomial ν k)} {g g' : Prop}

omit [Finite ν] in
theorem aux_sym_11009.aux_decl_179 (h : aux_sym_11009 S ξ) (e : auxDef_13048 k (adjoin k (range ξ)) ↔ g) : AuxStruct54 S g :=
  ⟨_, _, _, _, aux_lem_30252 ξ, fun P => (aux_decl_809 ξ P).trans (h P), e⟩

theorem AuxStruct54.aux_lem_361 [CharZero k] (sub : aux_sym_9017.auxDef_6731) (a : AuxStruct54 S g) (b : AuxStruct54 S g') : g ↔ g' := by
  obtain ⟨K, _, _, ξ, t, p, e⟩ := a
  obtain ⟨L, _, _, η, t', p', e'⟩ := b
  exact e.symm.trans (Iff.trans ⟨aux_sym_369 sub t t' fun P => (p P).trans (p' P).symm, aux_sym_369 sub t' t fun P => (p' P).trans (p P).symm⟩ e')

variable [CharZero k] [IsAlgClosed k] (sub : aux_sym_9017.auxDef_6731) (down : aux_sym_9017.AuxNs5791) (aux_sym_4751 : aux_sym_9017.auxDef_5391) (F : Type) [Field F] [Algebra k F] [IsAlgClosed F]
include sub down aux_sym_4751

theorem AuxStruct54.ext (a : AuxStruct54 S g) : AuxStruct54 (MvPolynomial.map (algebraMap k F) '' S) g := by
  obtain ⟨K, _, _, ξ, top, p, e⟩ := a
  obtain ⟨L, _, _, _, _, j, fr⟩ := aux_sym_4751.2 k K (aux_sym_9430 top) F
  have le : adjoin k (range ξ) ≤ ((adjoin F (range (j ∘ ξ))).restrictScalars k).comap j :=
    adjoin_le_iff.2 (range_subset_iff.2 fun i => subset_adjoin F (range (j ∘ ξ)) ⟨i, rfl⟩)
  have t' : adjoin F (range (j ∘ ξ)) = ⊤ := top_le_iff.1 (fr.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun a => le (top.ge trivial))))
  exact ⟨L, _, _, j ∘ ξ, t', p.ext j (aux_sym_4751.1 k F L K j (aux_sym_9430 top) aux_sym_3431 fr).2.1,
    Iff.trans ⟨down k F L K j (aux_sym_9430 top) fr, fun g => sub k F L K j g (aux_sym_9430 t') (aux_lem_24894 fr.1)⟩ e⟩

theorem AuxStruct54.aux_sym_81 (a : AuxStruct54 (MvPolynomial.map (algebraMap k F) '' S) g) : AuxStruct54 S g := by
  obtain ⟨L, _, _, ξ, -, p, -⟩ := id a
  let := ((algebraMap F L).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F L := .of_algebraMap_eq' rfl
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  exact p.aux_sym_81.aux_decl_179 (((p.aux_sym_81.aux_decl_179 Iff.rfl).ext sub down aux_sym_4751 F).aux_lem_361 sub a)
end

section
variable {Q k k' ι ν : Type} [Field Q] [CharZero Q] [Field k] [Field k'] [Algebra Q k] [Algebra Q k'] [IsAlgClosed k] [IsAlgClosed k'] [Finite ν]
  {T : Set (MvPolynomial (ι ⊕ ν) Q)} {g : Prop} (sub : aux_sym_9017.auxDef_6731) (down : aux_sym_9017.AuxNs5791) (aux_sym_4751 : aux_sym_9017.auxDef_5391)
include sub down aux_sym_4751

theorem aux_sym_302 (φ : k →ₐ[Q] k') (z : ι → k) : AuxStruct54 (aux_sym_18 (φ ∘ z) '' T) g ↔ AuxStruct54 (aux_sym_18 z '' T) g := by
  let := (φ : k →+* k').toAlgebra
  have := charZero_of_injective_algebraMap (algebraMap Q k).injective
  have e : aux_sym_18 (φ ∘ z) '' T = MvPolynomial.map (algebraMap k k') '' (aux_sym_18 z '' T) := by
    rw [image_image]
    exact image_congr fun A _ => (aux_lem_25266 φ z A).symm
  rw [e]
  exact ⟨AuxStruct54.aux_sym_81 sub down aux_sym_4751 k', AuxStruct54.ext sub down aux_sym_4751 k'⟩

theorem aux_decl_130 {c : ι → k} {c' : ι → k'} (h : ∀ P : MvPolynomial ι Q, aeval c P = 0 ↔ aeval c' P = 0) (a : AuxStruct54 (aux_sym_18 c '' T) g) :
    AuxStruct54 (aux_sym_18 c' '' T) g := by
  obtain ⟨M, _, _, _, z, φ, φ', rfl, rfl⟩ := aux_decl_428 h
  exact (aux_sym_302 sub down aux_sym_4751 φ' z).2 ((aux_sym_302 sub down aux_sym_4751 φ z).1 a)
end

theorem low (aux_sym_7649 : aux_sym_9017.auxDef_12162) (model : aux_sym_9017.auxDef_11663) (cert : aux_sym_9017.cardDef_131) {k F G E σ κ : Type} [Field k] [CharZero k] [Field F] [CharZero F] [Field G] [Field E]
    {B : ℕ → Type} [∀ n, Field (B n)] {ϖ : (∀ n, B n) →+* G} [∀ n, Algebra k (B n)] [Algebra F E] {π : (ℕ → k) →+* F} (l : AuxNs6770 π) (aux_sym_6553 : AuxNs6770 ϖ)
    (ρ : E →+* G) (h : ∀ f, ρ (algebraMap F E (π f)) = ϖ fun n => algebraMap k (B n) (f n)) {ξ : ∀ n, σ → B n} [Finite σ] [Fintype κ]
    {y : σ → E} (hy : ∀ i, ρ (y i) = ϖ fun n => ξ n i) (top : ∀ n, adjoin k (range (ξ n)) = ⊤) {e : κ → σ}
    (b : IsTranscendenceBasis F (y ∘ e)) (tb : ∀ᶠ n in hyperfilter ℕ, IsTranscendenceBasis k (ξ n ∘ e)) (g : auxDef_13048 F E) :
    ∃ n, auxDef_13048 k (B n) := by
  classical
  obtain ⟨D, hD, -⟩ := (aux_sym_7649 F E g.1 κ _ b).1
  obtain ⟨M, x, θ, m, N, aux_sym_5355⟩ := model F E g.1 κ _ D hD g
  have this (n) : ∃ D' : κ → Derivation k (B n) (B n), IsTranscendenceBasis k (ξ n ∘ e) → AuxStruct153 (ξ n ∘ e) D' := by
    by_cases c : IsTranscendenceBasis k (ξ n ∘ e)
    · exact (aux_sym_7649 k (B n) (aux_sym_9430 (top n)) κ _ c).1.exists.imp fun _ p _ => p
    · exact ⟨0, fun p => (c p).elim⟩
  choose D' hD' using this
  have r (a) (u : E) (f) (p : ϖ f = ρ u) : ρ (D a u) = ϖ fun n => D' n a (f n) := by
    let := ρ.toAlgebra
    let := (ρ.comp (algebraMap F E)).toAlgebra
    have : IsScalarTower F E G := .of_algebraMap_eq' rfl
    choose Δ hΔ using fun a => derivation_eq_of_alg_hom_lem l aux_sym_6553 ρ h (fun _ => rfl) fun n => D' n a
    refine (AuxNs1453.aux_sym_81 b hD.dual (D' := Δ) (fun a c => (congrArg (Δ a) (hy (e c))).trans ((hΔ a _).trans
      (((aux_sym_6553.eq _ (if a = c then 1 else 0)).2 (tb.mono fun n q => ((hD' n q).dual a c).trans ?_)).trans ?_))) a u).symm.trans
        ((congrArg (Δ a) p.symm).trans (hΔ a f))
    · split_ifs <;> rfl
    · split_ifs <;> simp
  choose x' hx using fun i => aux_sym_6553.aux_sym_1139 (ρ (x i))
  obtain ⟨θ', hθ⟩ := aux_sym_6553.aux_sym_1139 (ρ θ)
  have aux_sym_10903 : aux_sym_10453 ϖ ρ (aux_sym_251 F x) fun n => aux_sym_251 k fun i => x' i n :=
    ⟨_, inferInstance, x, fun n i => x' i n, rfl, fun _ => rfl, fun i => (hx i).symm⟩
  have aux_sym_2220 : aux_sym_10453 ϖ ρ (aux_sym_9497 F (fun a => D a) x) fun n => aux_sym_9497 k (fun a => D' n a) fun i => x' i n :=
    ⟨Option κ → Fin M, inferInstance, fun J => aux_decl_357 (fun a => D a) (x ∘ J), fun n J => aux_decl_357 (fun a => D' n a) ((fun i => x' i n) ∘ J), rfl,
      fun _ => rfl, fun J => det_eq_of_matrix_ring_hom_lem_4 ρ fun a c => by
        cases a with
        | none => exact (hx _).symm
        | some a => exact r a _ _ (hx _)⟩
  have c1 := aux_lem_13917 l aux_sym_6553 ρ h ((aux_sym_10453.aux_sym_62 hθ.symm).mul (aux_sym_10903.pow _)) ((aux_sym_2220.pow _).mul (aux_sym_10903.pow _)) aux_sym_5355.cert
  have mem (a) (f) (p : a ∈ insert 1 (range (y ∘ e))) (q : ρ a = ϖ f) : ∀ᶠ n in hyperfilter ℕ, f n ∈ range fun i => x' i n := by
    obtain ⟨i, rfl⟩ := aux_sym_5355.mem p
    exact ((aux_sym_6553.eq _ _).1 ((hx i).trans q)).mono fun n z => ⟨i, z⟩
  have c2 := mem 1 1 (.inl rfl) ((map_one ρ).trans (map_one ϖ).symm)
  have aux_sym_10146 := eventually_all.2 fun a => mem _ _ (.inr ⟨a, rfl⟩) (hy (e a))
  have aux_sym_10046 := eventually_all.2 fun i => eventually_mem_lem_2 l aux_sym_6553 ρ h (ξ := fun n i => x' i n) (fun i => (hx i).symm) (aux_sym_5355.top.ge trivial) (hy i)
  have aux_sym_4544 := Ultrafilter.eventually_not.2 fun z => aux_sym_5355.ne ((map_eq_zero ρ).1 (hθ.symm.trans ((aux_sym_6553.ker θ').2 z)))
  obtain ⟨n, ⟨p0, p1, p2⟩, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := ((tb.and (c1.and c2)).and (aux_sym_10146.and (aux_sym_10046.and aux_sym_4544))).exists
  exact ⟨n, (cert k (B n) (aux_sym_9430 (top n)) κ _ (D' n) (hD' n p0) M (fun i => x' i n) (θ' n) m N ⟨insert_subset p2 (range_subset_iff.2 aux_sym_838),
    top_le_iff.1 ((top n).ge.trans (adjoin_le_iff.2 (range_subset_iff.2 aux_sym_2364))), aux_sym_7726, aux_sym_5355.pos, p1⟩).1⟩

theorem aux_decl_25 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (sub : aux_sym_9017.auxDef_6731) (model : aux_sym_9017.auxDef_11663) (cert : aux_sym_9017.cardDef_131) (aux_sym_425 : aux_sym_9017.algHomDef_39) {Q k ι ν : Type} [Field Q] [CharZero Q] [Field k]
    [Algebra Q k] [IsAlgClosed k] [Finite ι] [Fintype ν] {T : Set (MvPolynomial (ι ⊕ ν) Q)} {g : Prop} {c : ℕ → ι → k}
    (a : ∀ n, AuxStruct54 (aux_sym_18 (c n) '' T) g) : ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra Q F) (z : ι → F),
      (∀ P : MvPolynomial ι Q, aeval z P = 0 ↔ ∀ᶠ n in hyperfilter ℕ, aeval (c n) P = 0) ∧ AuxStruct54 (aux_sym_18 z '' T) g := by
  choose B aux_sym_10569 aux_sym_2081 ξ top gp e using a
  obtain ⟨F, G, E, _, _, _, _, _, _, _, π, ϖ, ρ, y, l, aux_sym_6553, h, hk, hy, t⟩ := aux_lem_10969 k ξ
  have := charZero_of_injective_algebraMap (algebraMap Q k).injective
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨_, hq⟩ : ∃ _ : Algebra Q F, ∀ r, algebraMap Q F r = π fun _ => algebraMap Q k r :=
    ⟨((algebraMap k F).comp (algebraMap Q k)).toAlgebra, fun r => hk _⟩
  obtain ⟨p, pt⟩ := mvpoly_eventually_eq_zero_of_alg_hom_lem l aux_sym_6553 ρ h hq hy gp
  obtain ⟨κ, _, u, -, b⟩ := aux_lem_30476 t
  exact ⟨F, _, l.aux_decl_184, _, fun i => π fun n => c n i, l.aux_sym_4951 (RingHom.id F) (γ := algebraMap Q F) (g := fun _ => algebraMap Q k) hq
    (z := c) (y := fun i => π fun n => c n i) fun _ => rfl, E, _, _, y, t, p,
    fun q => (low aux_sym_7649 model cert l aux_sym_6553 ρ h hy top b (eventually_of_mvpoly_aeval_lem l aux_sym_6553 ρ h hy top pt b) q).elim fun n => (e n).1,
    fun q => (aux_sym_8834 sub t).1 (aux_lem_15459 sub aux_sym_425 l aux_sym_6553 ρ h hk hy pt id (fun _ => rfl) fun n => (aux_sym_8834 sub (top n)).2 ((e n).2 q))⟩

theorem aux_decl_83 : aux_sym_9017.auxDef_12925 := by
  intro aux_sym_7649 sub down aux_sym_4751 model cert aux_sym_425 _ ι ν _ _ T p hp
  by_contra H
  obtain ⟨s, s0, hs⟩ := aux_sym_56 p hp
  obtain ⟨M, _, _, _, hM⟩ := aux_sym_3790 ℚ ι
  have key (g : Prop) : ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra ℚ F) (z : ι → F),
      (∀ P : MvPolynomial ι ℚ, aeval z P = 0 ↔ P ∈ p) ∧ AuxStruct54 (aux_sym_18 z '' T) ¬ g := by
    have this (n) : ∃ c : ι → M, (∀ P ∈ p, aeval c P = 0) ∧ aeval c (s n) ≠ 0 ∧ AuxStruct54 (aux_sym_18 c '' T) ¬ g := by
      by_contra z
      refine H ⟨s n, s0 n, g, fun k _ _ _ c c1 c2 L _ _ ξ hξ => by_contra fun w => ?_⟩
      obtain ⟨c', e⟩ := hM k c
      refine z ⟨c', fun P m => (e P).1 (c1 P m), mt (e _).2 c2, aux_decl_130 sub down aux_sym_4751 e (aux_sym_11009.aux_decl_179 (ξ := ξ) (fun P => (hξ P).trans ?_)
        (iff_not_comm.1 (not_iff.1 w).symm))⟩
      simp only [forall_mem_image, aeval_eq_of_mvpoly_lem_226]
      exact forall_congr' fun x => ⟨fun a b => a fun A m => b m, fun a b => a fun A m => b A m⟩
    choose c c1 c2 aux_sym_10146 using this
    obtain ⟨F, _, _, _, z, aux_sym_7014, aux_sym_619⟩ := aux_decl_25 aux_sym_7649 sub model cert aux_sym_425 aux_sym_10146
    refine ⟨F, inferInstance, inferInstance, inferInstance, z, fun P => (aux_sym_7014 P).trans ⟨fun a => by_contra fun w => ?_, fun m => .of_forall fun n => c1 n P m⟩, aux_sym_619⟩
    obtain ⟨m, hm⟩ := hs P w
    obtain ⟨n, q, r⟩ := (a.and (aux_sym_960 m)).exists
    obtain ⟨R, e⟩ := hm n r
    exact c2 n (by rw [e, map_mul, q, zero_mul])
  obtain ⟨F, _, _, _, z, aux_sym_7014, aux_sym_619⟩ := key True
  obtain ⟨F', _, _, _, z', aux_sym_3055, aux_sym_2416⟩ := key False
  have := charZero_of_injective_algebraMap (algebraMap ℚ F').injective
  exact ((aux_decl_130 sub down aux_sym_4751 (fun P => (aux_sym_7014 P).trans (aux_sym_3055 P).symm) aux_sym_619).aux_lem_361 sub aux_sym_2416).2 not_false trivial

end aux_sym_9017.AuxNs2488
