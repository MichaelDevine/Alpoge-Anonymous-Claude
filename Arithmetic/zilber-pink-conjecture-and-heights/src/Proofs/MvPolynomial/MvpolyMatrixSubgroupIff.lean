import Proofs.Convex.ConvexIntermediateFieldMvpoly
import Proofs.IntermediateField.IntermediateFieldMvpolyComplexLe4
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq19
import Proofs.MvPolynomial.MvpolyAlgHomComplex10
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix54
import Proofs.Matrix.MatrixSubgroupComplexEq8
import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.MvPolynomial.MvpolyPolyMatrixEq86
import Proofs.Matrix.MatrixSubgroupFinset

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace aux_sym_4729.AuxNs6211.AuxNs2935
section
open aux_sym_6671 MvPolynomial AuxNs6332 U.AuxStruct4
variable {n r M R R' : ℕ} {L : MatrixSumStruct n} {J J' : Fin n → ℝ} {θ : Fin r → aux_sym_2504 L J → ℂ} {Λ : Subgroup (GL (Fin n) ℤ)} {ζ : ℂ}
theorem aux_iff_lem_1856 : MvpolyComplexCardStruct2 L J θ Λ R ζ ↔ mvpolySubgroupComplexDef_9 L (aux_sym_94 L J) (aux_sym_3558 L J) (fun _ => Λ) θ 0 R ζ :=
  ⟨fun h => ⟨h.card, (let ⟨k, a, b, c, e⟩ := h.form
      ⟨k, a, b, fun i => (iff_of_subgroup_complex_lem_3 L).1 (c i), fun j f hf => e j f ((iff_of_subgroup_complex_lem_3 L).2 hf)⟩), h.ne, h.sep, h.alg, h.eqn⟩,
   fun ⟨a, ⟨k, b, c, e, g⟩, p, q, s, t⟩ =>
    ⟨a, ⟨k, b, c, fun i => (iff_of_subgroup_complex_lem_3 L).2 (e i), fun j f hf => g j f ((iff_of_subgroup_complex_lem_3 L).1 hf)⟩, p, q, s, t⟩⟩
theorem aux_iff_lem_1339 : MvpolyComplexCardStruct2 L J θ (aux_sym_5807 L J M) R ζ ↔ AuxNs400 L J θ M R ζ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩⟩
theorem aux_lem_2986 (h : MvpolyComplexCardStruct2 L J θ Λ R ζ) (l : R ≤ R') : MvpolyComplexCardStruct2 L J θ Λ R' ζ :=
  have s : ∀ {σ} {P : MvPolynomial σ ℤ}, aux_sym_1601 R P → aux_sym_1601 R' P := fun u => ⟨u.1.trans l, fun m => (u.2 m).trans (Nat.cast_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩, h.ne, h.sep, h.alg.imp fun _ u => ⟨u.1, s u.2.1, u.2.2⟩,
    h.eqn.imp fun _ u => u.imp fun _ u => ⟨fun P m => s (u.1 P m), u.2⟩⟩
theorem aux_eq_lem_7172 (m : J ∈ aux_sym_94 L J') (h : MvpolyComplexCardStruct2 L J θ Λ R ζ) : ∃ θ', MvpolyComplexCardStruct2 L J' θ' Λ R ζ ∧ aux_decl_194 L J' θ' = aux_decl_194 L J θ := by
  obtain ⟨θ', p, q⟩ : ∃ θ', mvpolySubgroupComplexDef_9 L (aux_sym_94 L J') (aux_sym_3558 L J') (fun _ => Λ) θ' 0 R ζ ∧
      complexDef_326 L (aux_sym_94 L J') (aux_sym_3558 L J') θ' = complexDef_326 L (aux_sym_94 L J) (aux_sym_3558 L J) θ := by
    rw [← aux_eq_lem_2490 L m, ← aux_eq_lem_1704 L m]
    exact ⟨θ, aux_iff_lem_1856.1 h, rfl⟩
  exact ⟨θ', aux_iff_lem_1856.2 p, q⟩
theorem aux_lem_32482 (m : J ∈ aux_sym_94 L J') (h : Pair L J Λ M R) : Pair L J' Λ M R := by
  obtain ⟨r, r', Θ, θ, g, ζ, Z, a, b, c, d⟩ := h
  obtain ⟨aux_sym_2771, aux_sym_8407, aux_sym_6691⟩ := aux_eq_lem_7172 m b
  obtain ⟨θ', c1, c2⟩ := aux_eq_lem_7172 m (aux_iff_lem_1339.2 c)
  rw [aux_eq_lem_1778 (aux_eq_lem_2490 L m)] at c1
  exact ⟨r, r', aux_sym_2771, θ', g, ζ, Z, a, aux_sym_8407, aux_iff_lem_1339.1 c1, fun y u => by rw [aux_sym_6691, c2]; exact d y ((aux_eq_lem_2490 L m).ge u)⟩
theorem aux_sym_204 {G : Type} [Group G] {Γ Λ : Subgroup G} {T : Finset G} (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) :
    Γ.relIndex Λ ≠ 0 ∧ Γ.relIndex Λ ≤ T.card := by
  choose t t1 t2 using fun q : Λ ⧸ Γ.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rw [← show t q = t q' from congrArg Subtype.val e, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    exact (QuotientGroup.out_eq' q).symm.trans (((QuotientGroup.eq (s := Γ.subgroupOf Λ)).2 this).trans (QuotientGroup.out_eq' q'))
  have := Finite.of_injective _ i
  exact ⟨Nat.card_pos.ne', (Nat.card_le_card_of_injective _ i).trans_eq (Nat.card_eq_finsetCard T)⟩

end
open aux_sym_6671 aux_sym_4729.K aux_sym_4729.U.aux_sym_3755 AuxNs6332 U.AuxStruct4 MvPolynomial

theorem aux_sym_2864 (R : ℕ) : R < A 1 R := lt_ack_right 6 R
theorem aux_sym_966 (R : ℕ) : R ≤ A 1 R := (lt_ack_right 6 R).le
attribute [local irreducible] A
theorem aux_lem_29048 {n M R R' : ℕ} {L : MatrixSumStruct n} {J Λ} (h : Pair L J Λ M R) (l : R ≤ R') : Pair L J Λ M R' :=
  let ⟨r, r', Θ, θ, g, ζ, Z, a, b, c, d⟩ := h; ⟨r, r', Θ, θ, g, ζ, Z, a, aux_lem_2986 b l, aux_iff_lem_1339.1 (aux_lem_2986 (aux_iff_lem_1339.2 c) l), d⟩
section
variable {D : AuxStruct54} {M k r j N m c : ℕ} {θ : aux_sym_3583 D.n ℝ → Fin r → ℂ} {𝒯 : Finset (Finset (Fin r))} {Γ : Subgroup (aux_sym_5527 D.n)}
theorem triv (z : aux_sym_6058 c) : aux_sym_8690 D M (k * j) (fun _ (_ : Fin 1) => (Fin.elim0 : Fin 0 → ℂ)) (D.aux_sym_5807 M) 0 ∧
    AuxNs30 c (X (.inr none) : MvPolynomial (Fin r ⊕ Option (Fin 0)) ℂ) ∧ aux_sym_9773 (X (.inr none)) D (fun _ (_ : Fin 1) => (Fin.elim0 : Fin 0 → ℂ)) θ j :=
  ⟨⟨⟨fun _ a => a.elim0, fun _ _ => ⟨1, fun _ _ _ => Subsingleton.elim _ _⟩⟩, fun _ _ => Function.injective_of_subsingleton _, le_rfl,
    fun _ h => iff_of_true h fun _ _ => Subsingleton.elim _ _, fun _ => ⟨1, one_mem _, fun _ _ => Subsingleton.elim _ _⟩⟩,
    ⟨(totalDegree_X _).trans_le (le_trans (by decide) z), fun μ => aux_lem_1807 z (by rw [coeff_X']; split_ifs <;> simp)⟩,
    fun _ _ _ _ _ _ => by simp [AuxNs6211.ev], 0, fun _ _ => (norm_eq_zero.2 (Subsingleton.elim _ _)).trans_le (zero_mul _).ge⟩
theorem aux_sym_9503 (z : aux_sym_6058 c) (l : r + j + m ≤ c) (l' : k ≤ c) :
    ∃ n, k * (j + 1) + n ≤ A 1 c ∧ Nonempty (Fin n ≃ {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m)) := by
  have : aux_sym_2733 (aux_sym_4813 z) r 0 := ⟨show r ≤ c by omega⟩
  have : aux_sym_2733 (aux_sym_4813 z) j 0 := ⟨show j ≤ c by omega⟩
  have : aux_sym_2733 (aux_sym_4813 z) m 0 := ⟨show m ≤ c by omega⟩
  have : aux_sym_2733 (aux_sym_4813 z) k 0 := ⟨l'⟩
  exact ⟨Fintype.card ({p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m)), aux_le_lem_3231 z _, ⟨(Fintype.equivFin _).symm⟩⟩
variable (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (B : D.Base M θ 𝒯) (wt : AuxStruct23.aux_sym_7418 D M θ k)
include M0 aux_sym_7414 B wt
theorem aux_sym_105 (aux_sym_5923 : aux_sym_8754) (re : auxDef_9754) (aux_sym_5355 : complexDef_479) (one : ∀ T ∈ 𝒯, T.card = 1) (le : D.aux_sym_5807 M ≤ D.aux_sym_5807 1) (aux_sym_3336 : 0 < j) (z : aux_sym_6058 c)
    (l : r + j + m ≤ c) (l' : k ≤ c) (aux_sym_8322 : aux_sym_7604 c (· ∈ aux_sym_10149 D.X θ)) {u : _ → Fin N → Fin m → ℂ} {q Φ} (p : AuxNs30 c Φ)
    (c1 : aux_sym_8690 D M (k * j) u Γ q) (aux_sym_7136 : aux_sym_9773 Φ D u θ j) : Pair D.L D.y₀ Γ M (A 20 (A 1 c)) := by
  obtain ⟨c2, p2, aux_sym_6212⟩ := triv (D := D) (M := M) (k := k) (j := j) (θ := θ) z
  have aux_sym_10091 : 65536 ≤ A 1 c := Nat.le_trans z (aux_sym_966 c)
  obtain ⟨ζ, aux_sym_5355⟩ := aux_sym_5355 (A 1 c) aux_sym_10091
  have aux_sym_6643 : 0 < k * (j + 1) := Nat.mul_pos wt.1 j.succ_pos
  obtain ⟨n₁, l₁, ⟨e₁⟩⟩ := aux_sym_9503 (𝒯 := 𝒯) z l l'
  obtain ⟨n₂, l₂, ⟨e₂⟩⟩ := aux_sym_9503 (𝒯 := 𝒯) (j := j) (m := 0) z (by omega) l'
  obtain ⟨Θ, aux_sym_10146, aux_sym_10046⟩ := @aux_sym_5355 D Γ (c1.2.2.1.trans le) (k * (j + 1)) _ (_) (fun y => aux_sym_529 𝒯 j (θ y) (u y q)) n₁ e₁ aux_sym_6643 l₁
    (aux_sym_5923 D M k r θ 𝒯 M0 aux_sym_7414 B wt one j N m u Γ q Φ c aux_sym_3336 z l aux_sym_8322 p c1 aux_sym_7136)
    (re D M k r θ 𝒯 M0 aux_sym_7414 B wt one j N m u Γ q aux_sym_3336 c1)
  obtain ⟨θ', aux_sym_4544, aux_sym_6327⟩ := @aux_sym_5355 D (D.aux_sym_5807 M) le (k * (j + 1)) _ (_) (fun y => aux_sym_529 𝒯 j (θ y) Fin.elim0) n₂ e₂ aux_sym_6643 l₂
    (aux_sym_5923 D M k r θ 𝒯 M0 aux_sym_7414 B wt one j 1 0 (fun _ _ => Fin.elim0) _ 0 _ c aux_sym_3336 z (by omega) aux_sym_8322 p2 c2 aux_sym_6212)
    (re D M k r θ 𝒯 M0 aux_sym_7414 B wt one j 1 0 (fun _ _ => Fin.elim0) _ 0 aux_sym_3336 c2)
  refine ⟨n₂, n₁, Θ, θ', e₁.symm ∘ Prod.map id (Sum.map id Fin.elim0) ∘ e₂, ζ, _, e₁.symm.injective.comp ((Function.injective_id.prodMap
    (Function.injective_id.sumMap (Function.injective_of_subsingleton _))).comp e₂.injective), aux_sym_10146, aux_iff_lem_1339.1 aux_sym_4544,
    fun y u => ⟨aux_sym_10046 y u, (aux_sym_6327 y u).trans (congrArg _ (funext fun x => funext fun i => ?_))⟩⟩
  simp only [Function.comp, Equiv.apply_symm_apply]
  obtain ⟨p, a | a⟩ := e₂ i
  exacts [rfl, a.elim0]
theorem aux_sym_5928 (aux_sym_7230 : auxDef_6410) (sh : complexDef_325) {F : ℕ → ℕ} {R R' : ℕ} (Q : aux_sym_6445.aux_sym_2117 F D R) (h : R ≤ R') (v : aux_sym_10278.AuxNs5727 D Γ R') (le : Γ ≤ D.aux_sym_5807 M)
    (i0 : Γ.relIndex (D.aux_sym_5807 M) ≠ 0) (z : aux_sym_6058 c) (l₁ : D.n ≤ c) (l₂ : r ≤ c) (l₃ : k ≤ c) (l₄ : A 1 c ≤ j) :
    ∃ m ≤ F R' * (k * j + 1) ^ W.aux_decl_190 D, ∃ (u : _ → Fin (Γ.relIndex (D.aux_sym_5807 M)) → Fin m → ℂ), ∃ o, aux_sym_8690 D M (k * j) u Γ o :=
  sh D M (k * j) _ Γ le aux_sym_7414 i0 (fun n f => Q.dim R' h Γ _ n f v)
    (aux_sym_7230 D M k r θ 𝒯 M0 aux_sym_7414 B wt Γ le c _ z l₁ l₂ l₃ (l₄.trans (Nat.le_mul_of_pos_left j wt.1)))
theorem mid (aux_sym_7230 : auxDef_6410) (sh : complexDef_325) (aux_sym_10448 : auxDef_13116) (aux_sym_5923 : aux_sym_8754) (re : auxDef_9754) (aux_sym_5355 : complexDef_479) {F : ℕ → ℕ} (g : AuxStruct114 F) {R : ℕ} (b : aux_sym_6058 R)
    (one : ∀ T ∈ 𝒯, T.card = 1) (le : ∀ a, a ∣ M → D.aux_sym_5807 M ≤ D.aux_sym_5807 a) (Q : aux_sym_6445.aux_sym_2117 F D ((aux_sym_6872 g b).aux_sym_326 1)) (aux_sym_9982 : AuxNs73 D.L D.y₀ Γ R)
    (l : M ≤ R) (l' : D.n ≤ R) (n1 : r ≤ (aux_sym_6872 g b).aux_sym_326 2) (aux_sym_6544 : k ≤ (aux_sym_6872 g b).aux_sym_326 2) (aux_sym_8322 : aux_sym_7604 ((aux_sym_6872 g b).aux_sym_326 9) (· ∈ aux_sym_10149 D.X θ)) :
    Pair D.L D.y₀ (Γ ⊓ D.aux_sym_5807 M) M ((aux_sym_6872 g b).aux_sym_326 99) := by
  obtain ⟨T, t1, t2⟩ := aux_sym_9982.2
  obtain ⟨i0, aux_sym_7635⟩ := aux_sym_204 (Λ := D.aux_sym_5807 M) fun γ u => t2 γ (((aux_sym_6671.L.aux_lem_8125 D M).1 γ).1 u).1
  rw [← Subgroup.inf_relIndex_right] at i0 aux_sym_7635
  have v := aux_sym_10278.J.aux_sym_5190 (D := D) aux_sym_6671.L.aux_lem_8125 M0
  rw [inf_eq_left.2 (le 3 aux_sym_7414)] at v
  have mu := Subgroup.relIndex_mul_relIndex (Γ ⊓ D.aux_sym_5807 M) (D.aux_sym_5807 M) (D.aux_sym_5807 3) inf_le_right (le 3 aux_sym_7414)
  obtain ⟨j, aux_sym_7117⟩ : ∃ j, j = A 1 ((aux_sym_6872 g b).aux_sym_326 2) := ⟨_, rfl⟩
  have aux_sym_3336 : 0 < j := (Nat.zero_le _).trans_lt ((aux_sym_2864 _).trans_eq aux_sym_7117.symm)
  have : aux_sym_2733 (aux_sym_6872 g b) M 0 := ⟨l⟩
  have : aux_sym_2733 (aux_sym_6872 g b) D.n 0 := ⟨l'⟩
  have : aux_sym_2733 (aux_sym_6872 g b) r 2 := ⟨n1⟩
  have : aux_sym_2733 (aux_sym_6872 g b) k 2 := ⟨aux_sym_6544⟩
  have : aux_sym_2733 (aux_sym_6872 g b) j 3 := ⟨aux_sym_7117.le.trans (aux_sym_4865 g b 2 1 le_rfl)⟩
  have a1 : R * M ^ D.n ^ 2 ≤ (aux_sym_6872 g b).aux_sym_326 3 := aux_sym_5 _ _ _
  obtain ⟨m, m1, u, q, aux_sym_3836⟩ := aux_sym_5928 M0 aux_sym_7414 B wt aux_sym_7230 sh Q (R' := (aux_sym_6872 g b).aux_sym_326 3) (aux_sym_6872 g b).up ⟨inf_le_right.trans (le 3 aux_sym_7414),
    (Nat.mul_pos (Nat.pos_of_ne_zero i0) v.2.1).trans_eq mu, mu.ge.trans ((Nat.mul_le_mul (aux_sym_7635.trans t1) v.2.2).trans a1)⟩
    inf_le_right i0 ((aux_sym_6872 g b).aux_sym_8675 2) (aux_sym_5 _ _ _) n1 aux_sym_6544 aux_sym_7117.ge
  generalize (Γ ⊓ D.aux_sym_5807 M).relIndex (D.aux_sym_5807 M) = N at u q aux_sym_3836 aux_sym_7635
  have : aux_sym_2733 (aux_sym_6872 g b) N 0 := ⟨aux_sym_7635.trans t1⟩
  have a2 : (aux_sym_6872 g b).aux_sym_326 4 * (k * j + 1) ^ D.n ≤ (aux_sym_6872 g b).aux_sym_326 9 := aux_sym_5 _ _ _
  have : aux_sym_2733 (aux_sym_6872 g b) m 9 := ⟨m1.trans ((Nat.mul_le_mul ((aux_sym_6872 g b).aux_decl_289 3).ge (Nat.pow_le_pow_right (Nat.succ_pos _)
    ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)))).trans a2)⟩
  have a3 : D.n + r + j + N + m ≤ (aux_sym_6872 g b).aux_sym_326 12 := aux_sym_5 _ _ _
  have aux_sym_6438 : r + j + m ≤ (aux_sym_6872 g b).aux_sym_326 15 := aux_sym_5 _ _ _
  have aux_sym_6135 : F ((aux_sym_6872 g b).aux_sym_326 1) ≤ (aux_sym_6872 g b).aux_sym_326 12 := ((aux_sym_6872 g b).aux_decl_289 1).ge.trans (aux_sym_6872 g b).up
  obtain ⟨Φ, u', q', p1, c1, aux_sym_7136⟩ := aux_sym_10448 D M k r θ 𝒯 M0 aux_sym_7414 B wt j N m u _ q _ ((aux_sym_6872 g b).aux_sym_8675 12) a3
    (aux_sym_6445.aux_lem_29947 (Q.gen _ le_rfl M ⟨M0, aux_sym_7414, aux_sym_5 _ _ _⟩) aux_sym_6135) (P.aux_lem_13039 aux_sym_8322 (aux_sym_6872 g b).up) aux_sym_3836
  have e : A 20 ((aux_sym_6872 g b).aux_sym_326 12) ≤ (aux_sym_6872 g b).aux_sym_326 15 := (aux_sym_4865 g b 12 3 le_rfl).trans (aux_sym_6872 g b).up
  have e' : A 1 ((aux_sym_6872 g b).aux_sym_326 15) ≤ (aux_sym_6872 g b).aux_sym_326 16 := (aux_sym_4865 g b 15 1 le_rfl).trans (aux_sym_6872 g b).up
  exact aux_lem_29048 (aux_sym_105 M0 aux_sym_7414 B wt aux_sym_5923 re aux_sym_5355 one (le 1 (one_dvd M)) aux_sym_3336 ((aux_sym_6872 g b).aux_sym_8675 15) aux_sym_6438 (aux_sym_5 _ _ _) (P.aux_lem_13039 aux_sym_8322 (aux_sym_6872 g b).up)
    ⟨p1.1.trans e, fun μ => aux_lem_27089 (p1.2 μ) e⟩ c1 aux_sym_7136) ((aux_sym_4865 g b 16 3 e').trans (aux_sym_6872 g b).up)
end
theorem aux_sym_352 : auxDef_14177 := fun aux_sym_7230 sh aux_sym_10448 aux_sym_5923 re aux_sym_5355 F ok al n L J M s m sl M0 aux_sym_7414 l Γ aux_sym_9982 => by
  have g := ok.aux_sym_8744.1.toAuxStruct114
  have b : aux_sym_6058 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (aux_sym_6872 g b).aux_sym_326 i := fun i => le_self_add.trans ((aux_sym_6872 g b).up (Nat.zero_le i))
  have aux_sym_8008 : ∀ i, aux_sym_270 L ((aux_sym_6872 g b).aux_sym_326 i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', aux_sym_7167, aux_sym_4350⟩ := ok.aux_sym_3129 n L _ b (aux_sym_8008 0) J m
  rw [← aux_eq_lem_1778 (aux_eq_lem_2490 L aux_sym_7167)]
  refine aux_lem_32482 aux_sym_7167 ?_
  replace aux_sym_9982 : AuxNs73 L J' Γ s := by
    unfold AuxNs73 at aux_sym_9982 ⊢
    rwa [aux_eq_lem_16285 (aux_eq_lem_2490 L aux_sym_7167)]
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : AuxStruct54, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ aux_sym_7167⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : aux_sym_2788 D ((aux_sym_6872 g b).aux_sym_326 1) := ⟨(aux_sym_6872 g b).aux_sym_8675 1, aux_sym_8008 1, aux_sym_4350⟩
  have lv : AuxNs34 M ((aux_sym_6872 g b).aux_sym_326 1) := ⟨M0, aux_sym_7414, l.trans (o 1)⟩
  obtain ⟨S, N, aux_sym_6833⟩ := aux_exists_lem_475 ok.aux_sym_5355
  have e2 := (aux_sym_6872 g b).aux_decl_289 1
  have u0 : aux_sym_849 ((aux_sym_6872 g b).aux_sym_326 1) ≤ (aux_sym_6872 g b).aux_sym_326 2 := (ok.aux_sym_8744.1.aux_sym_1305 _).trans e2.ge
  obtain ⟨n1, ⟨k, aux_sym_6544, -, aux_sym_5270, aux_sym_4243, -, full⟩, one, -, -⟩ := N.nm D M _ sd lv
  have : aux_sym_2733 (aux_sym_6872 g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  obtain ⟨α, a1, a2, a3⟩ := G.aux_eq_lem_11999 (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.aux_sym_8744 D D α 0 M M _ sd sd lv lv a1 (fun _ => aux_lem_1807 sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have aux_sym_8322 : aux_sym_7604 ((aux_sym_6872 g b).aux_sym_326 9) (· ∈ aux_sym_10149 D.X ((S.C D).θ M)) := P.aux_lem_13039 ((((aux_sym_7622.aux_decl_157 (s := aux_sym_6872 g b) (P.aux_lem_13039 gp u0)).comp _
    (fun x => (x, x)) _).aux_decl_314 fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((aux_sym_6872 g b).up (by decide))
  have B := ((S.C D).base M M0 aux_sym_7414).1
  have aux_sym_1524 := fun γ => ((aux_sym_6671.L.aux_lem_8125 D M).1 γ).1
  have le : ∀ a, a ∣ M → D.aux_sym_5807 M ≤ D.aux_sym_5807 a := fun a d γ u =>
    ((aux_sym_6671.L.aux_lem_8125 D a).1 γ).2 ⟨(aux_sym_1524 γ u).1, fun i j => (Int.natCast_dvd_natCast.2 d).trans ((aux_sym_1524 γ u).2 i j)⟩
  have wt : AuxStruct23.aux_sym_7418 D M ((S.C D).θ M) k := ⟨aux_sym_5270, fun j f => ⟨full j f, fun ⟨P, p, e⟩ => ⟨aux_sym_10665.P.aux_sym_9876 (AuxNs5707.aux_lem_1535 aux_sym_4243 p).1 e, fun γ u y v => by
    rw [e y v, e _ ((aux_sym_1524 γ u).1.2.le ⟨y, v, rfl⟩)]
    exact (AuxNs5707.aux_lem_1535 aux_sym_4243 p).2 γ u y v⟩⟩⟩
  exact aux_lem_29048 (mid M0 aux_sym_7414 B wt aux_sym_7230 sh aux_sym_10448 aux_sym_5923 re aux_sym_5355 g b one le (al D _ sd).1 ⟨aux_sym_9982.1, aux_sym_9982.2.imp fun _ t => ⟨t.1.trans (o 0), t.2⟩⟩ (l.trans (o 0))
    (aux_sym_8008 0).1 (n1.trans u0) (aux_sym_6544.trans u0) aux_sym_8322) (G.aux_le_lem_10362 g ok.aux_sym_8744.2 s b)

end aux_sym_4729.AuxNs6211.AuxNs2935
