import Proofs.MvPolynomial.MvpolyMatrixCard
import Proofs.Matrix.MatrixDetLinearMap4

namespace aux_sym_9917

open AuxNs1944 aux_sym_2950 aux_sym_1701 AuxNs2092.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : AuxStruct297} [NumberField M] {E : ℚ → aux_sym_4014} {θ : aux_sym_9092 n → aux_sym_4014}
  {Φ : AuxNs181 M →* AddMonoid.End (aux_sym_9092 n ⧸ AuxStruct291 n)} {e : aux_sym_4014 →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (aux_sym_9092 n)} {R : Finset (aux_sym_9092 n)} {F : V n → ℂ}
section
variable {W κ : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {Λ : AddSubgroup W}
  [Fintype κ] [DecidableEq κ] {u v : κ → W}

structure AuxNs1068 (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) (Λ : AddSubgroup W) (u v : κ → W) : Prop where
  aux_sym_10153 : ∀ i j, β (u i) (u j) = 0
  aux_sym_4028 : ∀ i j, β (v i) (v j) = 0
  aux_sym_6921 : ∀ i j, β (u i) (v j) = if i = j then 1 else 0
  mem : ∀ i, u i ∈ Λ ∧ v i ∈ Λ

theorem AuxNs1068.aux_sym_294 (alt : ∀ x y, β x y = -β y x) (G : AuxNs1068 β Λ u v) :
    LinearIndependent ℚ (Sum.elim u v) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_sum_type] at ha
  rcases i with i | i
  · simpa [LinearMap.sum_apply, G.aux_sym_4028, G.aux_sym_6921] using congrArg (fun x => β x (v i)) ha
  · simpa [G.aux_sym_10153, G.aux_sym_6921] using congrArg (β (u i)) ha

theorem AuxNs1068.aux_sym_302 (alt : ∀ x y, β x y = -β y x) (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) (G : AuxNs1068 β Λ u v) {w : W} (hΛ : w ∈ Λ)
    (hw : T.linearMapSumDef_9 β u v w ≠ 0) : ∃ u' v' : Option κ → W, AuxNs1068 β Λ u' v' := by
  have aux_sym_7407 : ∀ i j, β (v i) (u j) = if j = i then -1 else 0 := fun i j => by
    rw [alt, G.aux_sym_6921]; split_ifs <;> simp
  have aux_sym_8686 : ∀ w j, β (T.linearMapSumDef_9 β u v w) (u j) = 0 ∧ β (T.linearMapSumDef_9 β u v w) (v j) = 0 := fun w j => by
    constructor <;> simp [T.linearMapSumDef_9, LinearMap.sum_apply, G.aux_sym_10153, G.aux_sym_4028, G.aux_sym_6921, aux_sym_7407]
  have aux_sym_10448 : ∀ {a b c}, a ∈ Λ → b ∈ Λ → c ∈ Λ → β a b • c ∈ Λ := fun ha hb hc => by
    obtain ⟨z, hz⟩ := (du _).1 ha _ hb
    rw [hz, Int.cast_smul_eq_zsmul]
    exact zsmul_mem hc z
  have mem : ∀ w ∈ Λ, T.linearMapSumDef_9 β u v w ∈ Λ := fun w hw => sub_mem hw (sub_mem
    (sum_mem fun i _ => aux_sym_10448 hw (G.mem i).2 (G.mem i).1)
    (sum_mem fun i _ => aux_sym_10448 hw (G.mem i).1 (G.mem i).2))
  have hx := aux_sym_8686 w
  have hx' := mem w hΛ
  generalize T.linearMapSumDef_9 β u v w = x at hw hx hx'
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic
    ((Λ.map (β x).toAddMonoidHom).comap (Int.castAddHom ℚ))
  have k : ∀ b ∈ Λ, ∃ z : ℤ, β x b = z * d := fun b hb => by
    obtain ⟨z, hz⟩ := (du _).1 hx' b hb
    obtain ⟨t, rfl⟩ := AddSubgroup.mem_closure_singleton.1 (hd.le (show z ∈ _ from ⟨b, hb, hz⟩))
    exact ⟨t, by simpa using hz⟩
  have d0 : (d : ℚ) ≠ 0 := fun e => hw (nd x fun y hy => by simpa [e] using k y hy)
  obtain ⟨y, aux_sym_2778, y2⟩ := hd.ge (AddSubgroup.mem_closure_singleton_self d)
  replace y2 : β x y = d := y2
  have hy := aux_sym_8686 y
  have a : β x (T.linearMapSumDef_9 β u v y) = d := by simp [T.linearMapSumDef_9, hx, y2]
  have hy' := mem y aux_sym_2778
  generalize T.linearMapSumDef_9 β u v y = y at hy a hy'
  have z0 : ∀ x, β x x = 0 := fun x => by have := alt x x; linarith
  have aux_sym_2220 : ∀ {x}, (∀ j, β x (u j) = 0 ∧ β x (v j) = 0) → ∀ j, β (u j) x = 0 ∧ β (v j) x = 0 :=
    fun h j => by rw [alt (u j), alt (v j)]; simp [h]
  refine ⟨fun i => i.elim ((d : ℚ)⁻¹ • x) u, fun i => i.elim y v, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i) (_ | j) <;> simp [z0, hx, aux_sym_2220 hx, G.aux_sym_10153]
  · rintro (_ | i) (_ | j) <;> simp [z0, hy, aux_sym_2220 hy, G.aux_sym_4028]
  · rintro (_ | i) (_ | j) <;> simp [a, d0, hx, aux_sym_2220 hy, G.aux_sym_6921]
  · rintro (_ | i)
    · refine ⟨(du _).2 fun b hb => (k b hb).imp fun z hz => ?_, hy'⟩
      simp [hz, mul_comm (z : ℚ), d0]
    · exact G.mem i

theorem aux_eq_zero_lem_241 [Module.Finite ℚ W] (alt : ∀ x y, β x y = -β y x)
    (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      AuxNs1068 β Λ u v ∧ ∀ w ∈ Λ, T.linearMapSumDef_9 β u v w = 0 := by
  by_contra! h
  have key : ∀ n : ℕ, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      AuxNs1068 β Λ u v ∧ n ≤ Fintype.card κ := fun n => by
    induction n with
    | zero => exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim,
        ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨κ, _, _, u, v, G, hn⟩ := ih
      obtain ⟨w, h1, h2⟩ := h κ _ _ u v G
      obtain ⟨u', v', G'⟩ := G.aux_sym_302 alt nd du h1 h2
      exact ⟨_, inferInstance, inferInstance, u', v', G', by simpa using hn⟩
  obtain ⟨κ, _, _, u, v, G, hn⟩ := key (Module.finrank ℚ W + 1)
  have := (G.aux_sym_294 alt).fintype_card_le_finrank
  rw [Fintype.card_sum] at this
  omega

end

noncomputable def aux_sym_6001 (n : Type) [Fintype n] : Module.Basis (n ⊕ n) ℚ (aux_sym_9092 n) :=
  (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)

def linearMapDef_116 (n : Type) [Fintype n] : LinearMap.BilinForm ℚ (aux_sym_9092 n) :=
  LinearMap.mk₂ ℚ aux_sym_4960 (fun _ _ _ => by simp [aux_sym_4960]; ring) (fun _ _ _ => by simp [aux_sym_4960]; ring)
    (fun _ _ _ => by simp [aux_sym_4960]; ring) fun _ _ _ => by simp [aux_sym_4960]; ring

omit [DecidableEq n] in
theorem aux_eq_lem_4654 (a : aux_sym_9092 n) : ∀ i, (aux_sym_6001 n).repr a i = Sum.elim a.1 a.2 i := by
  rintro (i | i) <;> simp [aux_sym_6001]

theorem aux_eq_lem_11162 (a : aux_sym_9092 n) (i : n) :
    aux_sym_4960 a (aux_sym_6001 n (.inr i)) = a.1 i ∧ aux_sym_4960 a (aux_sym_6001 n (.inl i)) = -a.2 i := by
  simp [aux_sym_6001, aux_sym_4960, Module.Basis.prod_apply]

omit [DecidableEq n] in
theorem aux_eq_lem_16521 (a b : aux_sym_9092 n) : linearMapDef_116 n a b = -linearMapDef_116 n b a := by
  simp [linearMapDef_116, aux_sym_4960, dotProduct_comm]

omit [DecidableEq n] in
theorem aux_iff_lem_1912 {a : aux_sym_9092 n} : a ∈ AuxStruct291 n ↔ ∀ i, ∃ z : ℤ, (aux_sym_6001 n).repr a i = z := by
  simp [AuxStruct291, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff, aux_eq_lem_4654,
    eq_comm]

theorem aux_mem_lem_2526 (i) : aux_sym_6001 n i ∈ AuxStruct291 n := aux_iff_lem_1912.2 fun j => ⟨if i = j then 1 else 0, by
  simp [Finsupp.single_apply]⟩

omit [DecidableEq n] in
theorem aux_eq_lem_3110 {a b : aux_sym_9092 n} (ha : a ∈ AuxStruct291 n) (hb : b ∈ AuxStruct291 n) : ∃ z : ℤ, aux_sym_4960 a b = z := by
  choose x hx using aux_iff_lem_1912.1 ha
  choose y hy using aux_iff_lem_1912.1 hb
  simp only [aux_eq_lem_4654] at hx hy
  refine ⟨∑ i, x (.inl i) * y (.inr i) - ∑ i, x (.inr i) * y (.inl i), ?_⟩
  simp [aux_sym_4960, dotProduct, ← hx, ← hy]

theorem aux_eq_zero_lem_2093 {ι : Type} (v : Module.Basis ι ℚ (aux_sym_9092 n)) {a : aux_sym_9092 n} (h : ∀ i, aux_sym_4960 (v i) a = 0) :
    a = 0 := by
  have : (linearMapDef_116 n).flip a = 0 := v.ext h
  have k := fun i => (aux_eq_lem_16521 a (aux_sym_6001 n i)).trans (congrArg Neg.neg (LinearMap.congr_fun this _))
  refine Prod.ext (funext fun i => (aux_eq_lem_11162 a i).1.symm.trans ((k _).trans neg_zero))
    (funext fun i => neg_eq_zero.1 ((aux_eq_lem_11162 a i).2.symm.trans ((k _).trans neg_zero)))

end aux_sym_9917
