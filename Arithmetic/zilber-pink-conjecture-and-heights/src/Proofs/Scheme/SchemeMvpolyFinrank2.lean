import Proofs.MvPolynomial.MvpolyComplex7
import Proofs.MvPolynomial.MvpolyMatrixRingHomIff4
import Proofs.Complex.ComplexSubset2

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.T
open aux_sym_6671 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279 AuxNs6218 Module
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F
open aux_sym_2832 (aux_decl_215)
open aux_sym_2832.aux_sym_220 (up aux_sym_840 aux_lem_20289 aux_eq_lem_127 aux_decl_44 aux_lem_25174)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r}

theorem submodule_lem_13 (V : Type) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Countable V] : Countable (Submodule ℚ V) :=
  Function.Surjective.countable (show Function.Surjective fun s : Finset V => Submodule.span ℚ (s : Set V) from fun U => IsNoetherian.noetherian U)
theorem aux_lem_32782 : Countable (B.L r) :=
  have : Countable (aux_sym_9078.AuxNs196 (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have := submodule_lem_13 (aux_sym_9078.AuxNs196 (g + r) ℚ)
  have : Countable (aux_sym_9078.Lie (g + r)) := LieSubalgebra.toSubmodule_injective.countable
  have := submodule_lem_13 (aux_sym_3583 B.E.n ℚ)
  inferInstance
theorem aux_lem_2476 {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] {A A' : Submodule ℂ V} (h : A ≤ A') (t : Submodule ℂ V) :
    finrank ℂ A + finrank ℂ ↥(A' ⊓ t) ≤ finrank ℂ A' + finrank ℂ ↥(A ⊓ t) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, ← inf_assoc, inf_eq_left.2 h]
  exact Nat.add_le_add_right (Submodule.finrank_mono (sup_le h inf_le_left)) _
theorem aux_subset_lem_219 {l l' : B.L r} (h : l ≤ l') (z : B.P r) : aux_sym_179 l z ⊆ aux_sym_179 l' z := fun _ t => ⟨aux_sym_2832.aux_subset_lem_45 h.1 _ t.1, t.2.1, aux_sym_122.aux_sym_7129 h.2 t.2.2⟩
theorem aux_le_lem_6150 {V W : Set (B.P r)} (h : V ⊆ W) (z : B.P r) : AuxNs6218.aux_decl_380 V z ≤ AuxNs6218.aux_decl_380 W z :=
  Submodule.span_mono fun _ ⟨β, a, b, c⟩ => ⟨β, a, b.mono fun _ t => h t, c⟩
variable (a : AuxStruct182) (x : AuxStruct44) (aux_sym_8424 : auxDef_6380) (aux_sym_9946 : 3 ∣ M)
include a x aux_sym_8424 aux_sym_9946
theorem mem_of_complex_lem_183 {κ : Type} {θ : B.P r → κ → ℂ} (aux_sym_1403 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, aux_sym_5591 (θ x) (θ z) ↔ z ∈ aux_sym_1032 M (aux_sym_179 (aux_decl_215 g 𝔲, ⊥) x))
    {z} (m : z ∈ B.X r) {γ} (u : γ ∈ aux_sym_2832.aux_sym_5353 g r M) {δ} (v : δ ∈ B.D.aux_sym_5807 M) : aux_sym_192 γ δ z ∈ B.X r ∧ aux_sym_5591 (θ z) (θ (aux_sym_192 γ δ z)) :=
  let ⟨_, _, _, t, _⟩ := (aux_sym_8424 g r B).1 γ (aux_sym_2832.aux_sym_9218 a.l u) δ (aux_sym_10111 x.lv _ aux_sym_9946 v)
  ⟨(t z m).1, (aux_sym_1403 z m _ (t z m).1).2 ⟨γ, u, δ, v, z, ⟨aux_sym_2832.aux_mem_lem_1481 _ m.1, aux_sym_122.aux_mem_lem_1481 ((aux_lem_4089 B m.1).2 m.2)⟩, rfl⟩⟩

theorem of_scheme_finrank_lem (y : AuxStruct119) (l1 : finrankDef_40) (aux_sym_1247 : convexMvpolyDetDef) (aux_sym_8248 : aux_sym_7009) {B₂ : AuxNs6218 (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (aux_sym_9551 : auxDef_688 e)
    (aux_sym_4960 : ∀ S ∈ 𝔲, S.IsSymm) {κ κ₂ : Type} [Fintype κ] [Fintype κ₂] {θ : B.P r → κ → ℂ} {Θ : B₂.P (r + r) → κ₂ → ℂ} {𝒯 h_step_6179 ζ}
    (aux_sym_1403 : AuxNs400 (B.X r) θ 𝒯) (aux_sym_3644 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, aux_sym_5591 (θ x) (θ z) ↔ z ∈ aux_sym_1032 M (aux_sym_179 (aux_decl_215 g 𝔲, ⊥) x))
    (h_step_41041 : AuxNs400 (B₂.X (r + r)) Θ h_step_6179)
    (h_step_24116 : ∀ x ∈ B₂.X (r + r), ∀ z ∈ B₂.X (r + r), aux_sym_5591 (Θ x) (Θ z) ↔ z ∈ aux_sym_1032 M (aux_sym_179 (aux_decl_215 (g + g) (aux_sym_8753 𝔲), ⊥) x))
    (al : ∀ l x, aux_sym_5787 l x → aux_decl_215 g 𝔲 ≤ l.1 → auxDef_14139 (B.X r) (aux_sym_4243 θ) (aux_sym_1032 M (aux_sym_179 l x)) ∧
      dim (B.X r) (aux_sym_4243 θ) (aux_sym_1032 M (aux_sym_179 l x)) + finrank ℚ 𝔲 = aux_sym_5355 l x)
    (al₂ : ∀ l x, aux_sym_5787 l x → aux_decl_215 (g + g) (aux_sym_8753 𝔲) ≤ l.1 → auxDef_14139 (B₂.X (r + r)) (aux_sym_4243 Θ) (aux_sym_1032 M (aux_sym_179 l x)) ∧
      dim (B₂.X (r + r)) (aux_sym_4243 Θ) (aux_sym_1032 M (aux_sym_179 l x)) + finrank ℚ (aux_sym_8753 𝔲) = aux_sym_5355 l x)
    (aux_sym_6643 : ∀ W (𝒞 : Set (Set (B.P r))), auxDef_14139 (B.X r) (aux_sym_4243 θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, aux_sym_223 (B.X r) (aux_sym_4243 θ) Z) → W ⊆ ⋃₀ 𝒞 →
      ∃ Z ∈ 𝒞, W ⊆ Z) (aux_sym_6591 : Spec (B₂.X (r + r)) Θ (aux_sym_1043 M (aux_sym_8753 𝔲)) (aux_sym_251 M (aux_sym_8753 𝔲)) (AuxStruct232 M) ζ)
    (zp : auxDef_7149 (B₂.X (r + r)) (aux_sym_4243 Θ) (aux_sym_1043 M (aux_sym_8753 𝔲)))
    (c2 : ∀ W, aux_sym_223 (B.X r ×ˢ B.X r) (aux_sym_4243 fun p => aux_sym_5862 (θ p.1) (θ p.2)) W ↔ aux_sym_223 (B.X r ×ˢ B.X r) (aux_sym_4243 fun p => Θ (aux_sym_4775 e p.1 p.2)) W)
    {p} (hp : p ∈ B.X r) : auxDef_10868 (B.X r) (aux_sym_4243 θ) (aux_sym_9788 M 𝔲 p) ∧ auxDef_7149 (B.X r) (aux_sym_4243 θ) (aux_sym_9788 M 𝔲 p) := by
  have no := (a.G.f.fld_1818 _ _ _ _ _ aux_sym_1403).1
  have h_step_7724 := (a.G.f.fld_1818 _ _ _ _ _ h_step_41041).1
  have m : ∀ z ∈ B.X r, aux_sym_4775 e p z ∈ B₂.X (r + r) := fun z t => (aux_lem_21984 aux_sym_9551).2 ⟨hp, t⟩
  have m₂ : ∀ q ∈ B.X r ×ˢ B.X r, aux_sym_4775 e q.1 q.2 ∈ B₂.X (r + r) := fun q t => (aux_lem_21984 aux_sym_9551).2 t
  have ad := fun l Z => ((l1 _ (r + r) B₂).2 l Z).1
  have aux_sym_10648 := fun l Z => ((l1 _ (r + r) B₂).2 l Z).2
  have aux_sym_7758 := @aux_iff_lem_1820 g r M 𝔲 B B₂ e a y aux_sym_9551 p aux_sym_4960 aux_sym_8248
  obtain ⟨𝔭, p1, p2⟩ := (a.l.fld_1691 g r).2.1
  obtain ⟨E₂, e₂, p₂⟩ := y.pd B.E B.E
  have aux_sym_8248 := (aux_sym_8248 g r B B B₂ e E₂ e₂ aux_sym_9551 p₂).1 p hp
  have cl : ∀ W, aux_sym_223 (B.X r) (aux_sym_4243 θ) W ↔ aux_sym_223 (B.X r) (aux_sym_4243 fun z => Θ (aux_sym_4775 e p z)) W := fun W => ⟨fun c =>
    aux_sym_9758 ((c2 (B.X r ×ˢ W)).1 (aux_sym_429 (aux_lem_11904 (φ := fun q : B.P r × B.P r => θ q.2) (ψ := fun q : B.P r × B.P r => θ q.1)
      (aux_sym_9758 c Prod.snd id (Set.prod_mono_right (aux_sym_840 c))
      fun q t => ⟨t.2, fun _ => rfl, and_iff_right t.1⟩) fun q t => aux_sym_1403.ne _ t.1) Prod.swap fun _ _ => mul_comm _ _)) (Prod.mk p) id (aux_sym_840 c)
      fun z t => ⟨⟨hp, t⟩, fun _ => rfl, (and_iff_right hp).symm⟩, fun c => aux_sym_9434.2 ⟨aux_sym_840 c, fun z t n => by
    obtain ⟨k, P, u, v, w⟩ := (aux_sym_9434.1 c).2 z t n
    obtain ⟨k', P', u', v', w'⟩ := (aux_sym_9434.1 (of_complex_lem_430 (v := θ p) (ψ := θ) (aux_sym_9758 (X := B.X r) (W := {z ∈ B.X r | MvPolynomial.eval (Θ (aux_sym_4775 e p z)) P = 0}) ((c2 _).2
      ⟨{fun q : B.P r × B.P r => MvPolynomial.eval (Θ (aux_sym_4775 e q.1 q.2)) P}, Set.singleton_subset_iff.2 ⟨k, P, u, fun _ => trivial, rfl⟩, rfl⟩) (Prod.mk p) id
      (fun _ h => h.1) fun z t => ⟨⟨hp, t⟩, fun _ => rfl, and_congr (iff_of_true t ⟨hp, t⟩) (by simp)⟩))).2 z t fun h => w h.2
    exact ⟨k', P', u', fun q h => v' q ⟨aux_sym_840 c h, v q h⟩, w'⟩⟩⟩
  have aux_sym_2906 : aux_sym_223 (B₂.X (r + r)) (aux_sym_4243 Θ) (up (B₂.X (r + r)) Θ (aux_sym_4775 e p) (B.X r)) := by
    obtain ⟨𝔥, h⟩ := (a.l.fld_172 g r g r).2.2.2 𝔭 𝔭 𝔭 (fun A => (p1 A).1) le_rfl 𝔭.le_normalizer le_rfl
    have h1 : ∀ q ∈ B.X r ×ˢ B.X r, aux_sym_7570 (𝔥, ⊤) (aux_sym_4775 e q.1 q.2) := fun q t => ⟨(h _).2 ⟨_, _, rfl, (p2 _ t.1.1).1, (p2 _ t.2.1).1,
      (p2 _ t.1.1).2.1.ge t.2.1⟩, (aux_lem_4089 B₂ (m₂ q t).1).2 (m₂ q t).2, fun _ _ _ _ => trivial, L.aux_lem_29828⟩
    obtain ⟨o, w⟩ := ad _ _ (h1 (p, p) ⟨hp, hp⟩)
    have c := (al₂ _ _ o (aux_lem_1206 a.l (aux_mem_lem_428 aux_sym_4960) o.1.1 fun Y t => by
      obtain ⟨Z, u, Z', u', rfl⟩ := (aux_iff_lem_1302 a.l aux_sym_4960 hp.1 hp.1).1 t
      exact ((w _).2 (h1 ((Z, p.2), (Z', p.2)) ⟨⟨u.1, hp.2⟩, u'.1, hp.2⟩)).1)).1.1
    have c' : aux_sym_223 (B₂.X (r + r)) (aux_sym_4243 Θ) (up (B₂.X (r + r)) Θ (fun q : B.P r × B.P r => aux_sym_4775 e q.1 q.2) (B.X r ×ˢ B.X r)) := by
      convert c using 1
      refine Set.Subset.antisymm (fun Z ⟨t, q, u, v⟩ => aux_mem_lem_1626 c (aux_mem_lem_2483 ((w _).2 (h1 q u))) t v) ?_
      rintro _ ⟨γ, u, δ, v, ⟨Z, t⟩, z, rfl⟩
      obtain ⟨T, T', rfl, -⟩ := (h Z).1 ((w _).1 z).1
      obtain ⟨t, t', rfl⟩ := aux_sym_1815 e t
      have s := aux_mem_lem_1261 aux_sym_9551 (p := (T, t)) (z := (T', t')) ((w _).1 z)
      obtain ⟨i, j⟩ := mem_of_complex_lem_183 a x aux_sym_8424 aux_sym_9946 h_step_24116 ((aux_lem_21984 aux_sym_9551).2 s) u v
      exact ⟨i, ((T, t), (T', t')), s, j⟩
    convert aux_lem_20289 c' ((c2 _).1 (aux_lem_11904 (aux_sym_205 (φ := fun q : B.P r × B.P r => θ q.1) (aux_sym_1403.ne p hp) fun q t => aux_sym_1403.ne _ t.1) fun q t => aux_sym_1403.ne _ t.2))
      using 1
    refine Set.Subset.antisymm (fun Z ⟨t, z, u, v⟩ => ⟨t, (p, z), ⟨⟨hp, u⟩, of_complex_lem_892 _⟩, v⟩) fun Z ⟨t, q, ⟨u, v⟩, s⟩ =>
      ⟨t, q.2, u.2, aux_sym_2832.C.aux_lem_29024 (aux_mem_lem_1626 ((c2 _).2 (aux_sym_205 (h_step_41041.ne _ (m _ u.2)) fun q t => h_step_41041.ne _ (m₂ q t))) (p := (p, q.2))
        ⟨⟨hp, u.2⟩, of_complex_lem_892 _⟩ u (of_complex_lem_365 v (of_complex_lem_892 _))).2 s⟩
  have aux_sym_1904 : ∀ W, aux_sym_223 (B.X r) (aux_sym_4243 θ) W → {z ∈ B.X r | aux_sym_4775 e p z ∈ up (B₂.X (r + r)) Θ (aux_sym_4775 e p) W} = W :=
    fun W c => Set.ext fun z => ⟨fun h => (aux_lem_25174 m ((cl W).1 c) h.1).1 h.2, fun h => ⟨aux_sym_840 c h, (aux_lem_25174 m ((cl W).1 c) (aux_sym_840 c h)).2 h⟩⟩
  have hy : aux_sym_2832.K.ComplexNs2.AuxNs327 (B.X r) (aux_sym_4243 θ) (B₂.X (r + r)) (aux_sym_4243 Θ) (up (B₂.X (r + r)) Θ (aux_sym_4775 e p)) :=
    ⟨fun W W₁ => by ext T; simp only [aux_sym_2832.aux_sym_220.up, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or, and_or_left],
      by simp [aux_sym_2832.aux_sym_220.up], ⟨fun W c => ⟨aux_lem_20289 aux_sym_2906 ((cl W).1 c), fun T ⟨x, p, hp, e⟩ => ⟨x, p, aux_sym_840 c hp, e⟩⟩,
        fun W c W₁ c₁ e => by rw [← aux_sym_1904 W c, e, aux_sym_1904 W₁ c₁], fun W' c => ⟨_, (cl _).2 (aux_decl_44 m c.1), aux_eq_lem_127 m c.1 c.2⟩⟩,
      no.union, no.empty, ⟨∅, by simp, by simp⟩⟩
  have aux_sym_5884 : ∀ l z, aux_sym_7570 l (aux_sym_4775 e p z) → aux_decl_215 (g + g) (aux_sym_8753 𝔲) ≤ l.1 → auxDef_14139 (B.X r) (aux_sym_4243 θ) (aux_sym_1032 M {w | aux_sym_7570 l (aux_sym_4775 e p w)}) ∧
      dim (B.X r) (aux_sym_4243 θ) (aux_sym_1032 M {w | aux_sym_7570 l (aux_sym_4775 e p w)}) + finrank ℚ 𝔲 =
        finrank ℂ ↥(AuxNs6218.aux_decl_380 (aux_sym_179 l (aux_sym_4775 e p z)) (aux_sym_4775 e p z) ⊓ AuxNs6218.aux_decl_380 (aux_sym_4775 e p '' B.X r) (aux_sym_4775 e p z)) := fun l z h u => by
    have t := (aux_mem_lem_1261 aux_sym_9551 h).2
    obtain ⟨k, o, u', q⟩ := aux_sym_347 a y aux_sym_9551 aux_sym_4960 h u
    obtain ⟨k₁, o₁, q₁, d⟩ := aux_sym_8248 k z o
    obtain ⟨k₂, o₂, q₂, -⟩ := aux_sym_8248 (𝔭, ⊤) z ⟨(p2 _ t.1).1.aux_sym_9307 a.l, (aux_lem_4089 B t.1).2 t.2, fun _ _ _ _ => trivial, fun _ _ => L.aux_lem_29828⟩
    rw [show aux_sym_179 (𝔭, ⊤) z = B.X r from Set.ext fun w => ⟨fun s => ⟨s.1.1, (aux_lem_4089 B s.1.1).1 s.2.1⟩,
      fun s => ⟨(p2 _ t.1).2.1.ge s.1, (aux_lem_4089 B s.1).2 s.2, L.aux_lem_29828⟩⟩] at q₂
    have q₃ : aux_sym_179 l (aux_sym_4775 e p z) ∩ aux_sym_179 k₂ (aux_sym_4775 e p z) = aux_sym_179 k₁ (aux_sym_4775 e p z) := by
      rw [show aux_sym_179 k₂ (aux_sym_4775 e p z) = _ from q₂, show aux_sym_179 k₁ (aux_sym_4775 e p z) = _ from q₁, q]
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨s, w, -, rfl⟩
        exact ⟨w, ((ad _ _ h).2 _).1 s, rfl⟩
      · rintro _ ⟨w, s, rfl⟩
        exact ⟨((ad _ _ h).2 _).2 s, w, (aux_mem_lem_1261 aux_sym_9551 s).2, rfl⟩
    rw [← q, ← show aux_sym_179 k₂ (aux_sym_4775 e p z) = aux_sym_4775 e p '' B.X r from q₂, ← (aux_sym_1247 _ _ B₂ l _ (ad _ _ h).1).2.2.1 k₂ o₂,
      ((aux_sym_10648 _ _ (ad _ _ h).1).2.2.2 k₂ o₂).2.1, q₃, (aux_sym_1247 _ _ B₂ k₁ (aux_sym_4775 e p z) o₁).2.1, show aux_sym_5355 k₁ (aux_sym_4775 e p z) = _ from d]
    exact al k z o u'
  have aux_sym_8367 : ∀ S, aux_sym_9788 M 𝔲 p S → auxDef_14139 (B.X r) (aux_sym_4243 θ) S := fun S h => by
    obtain ⟨l, z, k, u, rfl⟩ := aux_sym_7758.1 h
    exact (aux_sym_5884 l z k u).1
  have am : ∀ z ∈ B.X r, aux_sym_7570 (aux_sym_2974 (aux_sym_8753 𝔲) (aux_sym_4775 e p z)) (aux_sym_4775 e p z) := fun z t => ((l1 _ _ B₂).1 _ (aux_mem_lem_428 aux_sym_4960) _ (m z t)).1
  let F := fun z => aux_sym_1032 M {w | aux_sym_7570 (aux_sym_2974 (aux_sym_8753 𝔲) (aux_sym_4775 e p z)) (aux_sym_4775 e p w)}
  have aux_sym_6746 : ∀ z ∈ B.X r, aux_sym_9788 M 𝔲 p (F z) := fun z t => aux_sym_7758.2 ⟨_, z, am z t, le_sup_right, rfl⟩
  have aux_sym_2767 : ∀ S, aux_sym_9788 M 𝔲 p S → ∀ z ∈ S, F z ⊆ S := fun S h => by
    obtain ⟨l, -, -, u, rfl⟩ := aux_sym_7758.1 h
    rintro _ ⟨γ, i, δ, j, w, s, rfl⟩
    refine (aux_subset_lem_64 fun t k => ?_).trans (aux_lem_19605 a fun _ s => (aux_mem_lem_1261 aux_sym_9551 s).2)
    have aux_sym_4542 := (aux_mem_lem_1261 aux_sym_9551 s).2
    have i' := aux_sym_2832.aux_sym_9218 a.l i
    have mt := (mem_of_complex_lem_183 a x aux_sym_8424 aux_sym_9946 aux_sym_3644 (aux_mem_lem_1261 aux_sym_9551 k).2 (inv_mem i) (inv_mem j)).1
    have aux_sym_6869 : aux_sym_192 γ δ (aux_sym_192 γ⁻¹ δ⁻¹ t) = t := by simpa using aux_lem_25809 a (aux_sym_2832.aux_lem_7420 a.l i') δ⁻¹ (aux_mem_lem_1261 aux_sym_9551 k).2
    obtain ⟨γ', c, δ', d, f⟩ := aux_eq_lem_8239 a aux_sym_9551 x.lv hp i' (aux_sym_10111 x.lv _ aux_sym_9946 j)
    have k' := ((ad _ _ (am _ (mem_of_complex_lem_183 a x aux_sym_8424 aux_sym_9946 aux_sym_3644 aux_sym_4542 i j).1)).2 _).2 k
    rw [f w aux_sym_4542, ← (aux_eq_lem_825 aux_sym_8424 l1 (aux_mem_lem_428 aux_sym_4960) c d (m w aux_sym_4542)).2.1, ← aux_sym_6869, f _ mt] at k'
    obtain ⟨Z, z, q⟩ := k'
    have z := ((ad _ _ s).2 _).1 (aux_subset_lem_219 (aux_le_lem_6824 a s u) _ z)
    refine ⟨γ, i, δ, j, _, ?_, aux_sym_6869.symm⟩
    rwa [Set.mem_setOf_eq, ← aux_lem_25809 a c δ' (m _ mt), ← q, aux_lem_25809 a c δ' ⟨z.1.1, (aux_lem_4089 B₂ z.1.1).1 z.2.1⟩]
  have ex : ∀ W, auxDef_14139 (B.X r) (aux_sym_4243 θ) W → ∃ z ∈ W, W ⊆ F z := fun W h => by
    have := @aux_lem_32782 _ (r + r) B₂
    obtain ⟨_, ⟨z, u, rfl⟩, v⟩ := aux_sym_6643 W (F '' W) h ((Set.countable_range fun l => aux_sym_1032 M {w | aux_sym_7570 l (aux_sym_4775 e p w)}).mono
      (by rintro _ ⟨z, -, rfl⟩; exact ⟨_, rfl⟩)) (by rintro _ ⟨z, u, rfl⟩; exact (aux_sym_8367 _ (aux_sym_6746 z (aux_sym_840 h.1 u))).1)
      fun z u => ⟨_, ⟨z, u, rfl⟩, aux_mem_lem_2483 (am z (aux_sym_840 h.1 u))⟩
    exact ⟨z, u, v⟩
  have le : ∀ W, auxDef_14139 (B.X r) (aux_sym_4243 θ) W → ∀ z ∈ W, W ⊆ F z → IsLeast {S | aux_sym_9788 M 𝔲 p S ∧ W ⊆ S} (F z) :=
    fun W h z u v => ⟨⟨aux_sym_6746 z (aux_sym_840 h.1 u), v⟩, fun S s => aux_sym_2767 S s.1 z (s.2 u)⟩
  have aux_sym_3724 : ∀ W, auxDef_14139 (B.X r) (aux_sym_4243 θ) W → ∀ z ∈ W, W ⊆ F z →
      aux_sym_3781 (B₂.X (r + r)) (aux_sym_4243 Θ) (aux_sym_1043 M (aux_sym_8753 𝔲)) (up (B₂.X (r + r)) Θ (aux_sym_4775 e p) W) + finrank ℚ (aux_sym_8753 𝔲) + dim (B.X r) (aux_sym_4243 θ) (F z) =
        aux_sym_3781 (B.X r) (aux_sym_4243 θ) (aux_sym_9788 M 𝔲 p) W + aux_sym_5355 (aux_sym_2974 (aux_sym_8753 𝔲) (aux_sym_4775 e p z)) (aux_sym_4775 e p z) := fun W h z u v => by
    have t := aux_sym_840 h.1 u
    obtain ⟨s1, s2⟩ := aux_sym_6591.least _ (m z t)
    have c := (aux_sym_6591.sub _ s1.1).1.1
    have c' := (cl _).2 (aux_decl_44 m c)
    have aux_sym_7098 : ∀ w ∈ F z, aux_sym_4775 e p w ∈ aux_sym_251 M (aux_sym_8753 𝔲) (aux_sym_4775 e p z) := by
      rintro _ ⟨γ, b, δ, d, w, f, rfl⟩
      obtain ⟨n1, aux_sym_6544⟩ := mem_of_complex_lem_183 a x aux_sym_8424 aux_sym_9946 aux_sym_3644 (aux_mem_lem_1261 aux_sym_9551 f).2 b d
      exact (aux_mem_lem_1626 c' ⟨(aux_mem_lem_1261 aux_sym_9551 f).2, aux_mem_lem_2483 (((ad _ _ (am z t)).2 _).2 f)⟩ n1 aux_sym_6544).2
    rw [aux_eq_lem_8918 a.G.f.fld_1254 no (le W h z u v), aux_eq_lem_8918 a.G.f.fld_1254 h_step_7724 (aux_sym_1043 := aux_sym_1043 M (aux_sym_8753 𝔲)) (Z := aux_sym_251 M (aux_sym_8753 𝔲) (aux_sym_4775 e p z))
      (W := up (B₂.X (r + r)) Θ (aux_sym_4775 e p) W)
      ⟨⟨s1.1, fun Z ⟨i, w, j, k⟩ => aux_mem_lem_1626 c (aux_sym_7098 w (v j)) i k⟩, fun S s => s2 ⟨s.1, s.2 ⟨m z t, z, u, of_complex_lem_892 _⟩⟩⟩,
      ← (al₂ _ _ (ad _ _ (am z t)).1 le_sup_right).2]
    have := aux_sym_2832.K.ComplexNs2.aux_lem_552 hy h.1
    unfold AuxNs6218.aux_sym_251
    omega
  refine ⟨⟨aux_sym_8367, fun W h => let ⟨z, u, v⟩ := ex W h; ⟨_, le W h z u v⟩⟩, fun V hV => Set.Finite.of_finite_image
    ((zp _ ((aux_sym_2832.K.ComplexNs2.aux_iff_lem_26 hy hV.1).1 hV)).subset ?_) (hy.B.injOn.mono fun W o => o.1.1)⟩
  rintro _ ⟨W, o, rfl⟩
  refine ⟨(aux_sym_2832.K.ComplexNs2.aux_iff_lem_26 hy o.1.1).1 o.1, aux_sym_2832.K.ComplexNs2.mono hy o.2.1, fun W' c1 c2 aux_sym_10146 => ?_⟩
  obtain ⟨W₁, c, rfl⟩ := aux_sym_2832.K.ComplexNs2.aux_lem_245 hy c1.1 (aux_sym_10146.trans (aux_sym_2832.K.ComplexNs2.aux_sym_4418 hy hV.1).2)
  have s := (aux_sym_2832.K.ComplexNs2.aux_iff_lem_26 hy c).2 c1
  have aux_sym_9323 := (aux_sym_2832.K.ComplexNs2.aux_sym_10564 hy o.1.1 c).2 c2
  have lt := o.2.2 W₁ s aux_sym_9323 (aux_sym_2832.K.ComplexNs2.aux_sym_169 hy c hV.1 aux_sym_10146)
  obtain ⟨z, u, v⟩ := ex W o.1
  obtain ⟨z₁, u₁, v₁⟩ := ex W₁ s
  obtain ⟨γ, b, δ, d, w, f, rfl⟩ := v₁ (aux_sym_9323.1 u)
  have aux_sym_4542 := (aux_mem_lem_1261 aux_sym_9551 f).2
  have d1 := aux_sym_3724 W o.1 w (aux_mem_lem_1626 o.1.1 u aux_sym_4542 (aux_sym_2832.C.aux_lem_7253 (mem_of_complex_lem_183 a x aux_sym_8424 aux_sym_9946 aux_sym_3644 aux_sym_4542 b d).2))
    (v.trans (aux_sym_2767 _ (aux_sym_6746 w aux_sym_4542) _ ⟨γ, b, δ, d, w, am w aux_sym_4542, rfl⟩))
  have d2 := aux_sym_3724 W₁ s z₁ u₁ v₁
  have d3 : dim _ _ (F w) + _ = _ := (aux_sym_5884 _ w (am w aux_sym_4542) le_sup_right).2
  have aux_sym_5663 : dim _ _ (F z₁) + _ = _ := (aux_sym_5884 _ w f le_sup_right).2
  have aux_sym_6133 := aux_lem_2476 (aux_le_lem_6150 (aux_subset_lem_219 (aux_le_lem_6824 a f le_sup_right) (aux_sym_4775 e p w)) (aux_sym_4775 e p w)) (AuxNs6218.aux_decl_380 (aux_sym_4775 e p '' B.X r) (aux_sym_4775 e p w))
  rw [(aux_sym_1247 _ _ B₂ _ _ (ad _ _ (am w aux_sym_4542)).1).2.1, (aux_sym_1247 _ _ B₂ _ _ (ad _ _ f).1).2.1,
    ← ((aux_sym_10648 _ _ (ad _ _ f).1).2.2.1 _ (((ad _ _ f).2 _).2 (am z₁ (aux_sym_840 c u₁)))).2.2.1] at aux_sym_6133
  omega
omit aux_sym_8424 aux_sym_9946

theorem aux_lem_1515 (y : AuxStruct119) (aux_sym_1247 : convexMvpolyDetDef) : auxDef_10781 := by
  intro aux_sym_8424 l1 _ aux_sym_8248 _ aux_sym_1403 _ al aux_sym_6643 S sp zp g
  refine aux_sym_2832.AuxNs1460.mono (aux_sym_2832.AuxNs1460.aux_decl_400 (aux_sym_2832.AuxNs1460.aux_decl_400 (aux_sym_2832.AuxNs1460.aux_decl_400 (a.b.fld_134 g) (aux_sym_2832.AuxNs1460.aux_decl_400 (a.b.fld_134 (g + g)) (a.b.fld_2600 (g + g))))
    (aux_sym_2832.AuxNs1460.aux_decl_400 (aux_sym_1403 g) (aux_sym_2832.AuxNs1460.aux_decl_400 (al g) (aux_sym_6643 g)))) (aux_sym_2832.AuxNs1460.aux_decl_400 (aux_sym_1403 (g + g)) (aux_sym_2832.AuxNs1460.aux_decl_400 (al (g + g)) (aux_sym_2832.AuxNs1460.aux_decl_400 (sp (g + g)) (zp (g + g)))))) ?_
  rintro M m0 ⟨⟨⟨⟨c, 𝒮, hg⟩, ⟨c₂, h_step_3401, hg₂⟩, mu⟩, aux_sym_1403, al, aux_sym_6643⟩, h_step_41041, al₂, sp, zp⟩ r 𝔲 𝒟 aux_sym_9946 B p hp
  obtain ⟨B₂, e, aux_sym_9551⟩ : ∃ (B₂ : AuxNs6218 (g + g)) (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n), auxDef_688 e :=
    let ⟨D, e, aux_sym_9551⟩ := y.pd B.D B.D
    let ⟨S, ρ, π, s⟩ := y.aux_sym_8210 (g + g)
    let ⟨E, f, q⟩ := y.pd S D
    ⟨⟨D, S, E, ρ, π, f, s, q⟩, e, aux_sym_9551⟩
  obtain ⟨h_step_169⟩ := mu (r + r) _ (aux_mem_lem_428 𝒟.symm)
  have b := ((S.C B.D).base M m0 aux_sym_9946).1
  have b₂ := ((S.C B₂.D).base M m0 aux_sym_9946).1
  obtain ⟨⟨𝒯, aux_sym_1403⟩, aux_sym_3644⟩ := aux_sym_1403 r 𝔲 𝒟 aux_sym_9946 B _ _ _ b
  obtain ⟨⟨h_step_6179, h_step_41041⟩, h_step_24116⟩ := h_step_41041 _ _ h_step_169 aux_sym_9946 B₂ _ _ _ b₂
  obtain ⟨ζ, -, sp⟩ := sp _ _ h_step_169 aux_sym_9946 B₂
  exact of_scheme_finrank_lem a x aux_sym_8424 aux_sym_9946 y l1 aux_sym_1247 aux_sym_8248 aux_sym_9551 𝒟.symm aux_sym_1403 aux_sym_3644 h_step_41041 h_step_24116 (al r 𝔲 𝒟 aux_sym_9946 B _ _ _ b) (al₂ _ _ h_step_169 aux_sym_9946 B₂ _ _ _ b₂)
    (aux_sym_6643 r 𝔲 𝒟 aux_sym_9946 B _ _ _ b).2 sp (zp _ _ h_step_169 aux_sym_9946 B₂)
    (aux_sym_5657 a x aux_sym_9551 aux_sym_9946 (a.b.aux_sym_9596 g r M c 𝒮 hg) (a.b.aux_sym_9596 _ _ M c₂ h_step_3401 hg₂) 𝒟 h_step_169 b b₂) hp
end AuxNs1671.T
