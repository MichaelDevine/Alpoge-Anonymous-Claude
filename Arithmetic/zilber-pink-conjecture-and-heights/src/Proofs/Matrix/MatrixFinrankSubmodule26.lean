import Proofs.Matrix.MatrixSubmoduleSubgroupDefs2
import Proofs.MvPolynomial.MvpolyMatrixComplexEq26

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9538
open Matrix Set aux_sym_6671.AuxStruct23 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279 Module
open AuxNs383.aux_sym_5238 (aux_sym_9434 aux_subset_lem_65)
variable {D D' E : AuxStruct54} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {x : aux_sym_3583 D.n ℝ} {y : aux_sym_3583 D'.n ℝ} {G : aux_sym_5898 E.n}

variable (e) in
def aux_decl_375 (G : aux_sym_5898 E.n) : aux_sym_5898 D.n := (G.comap (linearMapDef_122 ℚ e)).map (LinearMap.fst ℚ _ _)
variable (e) in
def aux_sym_6806 (G : aux_sym_5898 E.n) : aux_sym_5898 D'.n := (G.comap (linearMapDef_122 ℚ e)).comap (LinearMap.inr ℚ _ _)
theorem aux_lem_3240 {a} : a ∈ aux_decl_375 e G ↔ ∃ b, aux_sym_5035 e a b ∈ G := ⟨fun ⟨p, u, k⟩ => ⟨p.2, k ▸ u⟩, fun ⟨b, u⟩ => ⟨(a, b), u, rfl⟩⟩
theorem aux_iff_lem_1028 {b} : b ∈ aux_sym_6806 e G ↔ aux_sym_5035 e 0 b ∈ G := Iff.rfl
theorem eq_of_linear_map_lem_25 (φ : ℝ →ₗ[ℚ] ℚ) : φ ∘ aux_sym_5035 e x y = aux_sym_5035 e (φ ∘ x) (φ ∘ y) := aux_eq_lem_10637 x y φ
theorem aux_iff_lem_421 : y ∈ aux_sym_4713 (aux_sym_6806 e G) ↔ aux_sym_5035 e 0 y ∈ aux_sym_4713 G := by
  simp only [L.aux_lem_33201, eq_of_linear_map_lem_25, aux_iff_lem_1028]
  exact forall_congr' fun φ => by rw [show φ ∘ (0 : aux_sym_3583 D.n ℝ) = 0 from funext fun _ => φ.map_zero]
theorem aux_iff_lem_412 : x ∈ aux_sym_4713 (aux_decl_375 e G) ↔ ∃ y, aux_sym_5035 e x y ∈ aux_sym_4713 G := by
  refine ⟨fun u => ?_, fun ⟨y, u⟩ => L.aux_lem_33201.2 fun φ => aux_lem_3240.2 ⟨_, eq_of_linear_map_lem_25 φ ▸ L.aux_lem_33201.1 u φ⟩⟩
  obtain ⟨p, a, b⟩ := (L.aux_lem_31391 (W := ((aux_sym_4713 G).comap (linearMapDef_122 ℝ e)).map (LinearMap.fst ℝ _ _))).2 (fun a u =>
    let ⟨b, u⟩ := aux_lem_3240.1 u; ⟨(aux_sym_8218 a, aux_sym_8218 b), (congrArg (· ∈ aux_sym_4713 G) (aux_eq_lem_13913 a b)).mp (L.aux_sym_7515 u), rfl⟩) u
  exact ⟨p.2, b ▸ a⟩
variable (e) in
def aux_sym_120 (x : aux_sym_3583 D.n ℝ) (W : Set (aux_sym_3583 E.n ℝ)) : Set (aux_sym_3583 D'.n ℝ) := {y | aux_sym_5035 e x y ∈ W}
variable (e) in
def aux_sym_3409 (Z : Set (aux_sym_3583 D.n ℝ)) (V : Set (aux_sym_3583 D'.n ℝ)) : Set (aux_sym_3583 E.n ℝ) := {z | ∃ x ∈ Z, ∃ y ∈ V, z = aux_sym_5035 e x y}
theorem aux_sym_3611 {Z V} : aux_sym_5035 e x y ∈ aux_sym_3409 e Z V ↔ x ∈ Z ∧ y ∈ V :=
  ⟨fun ⟨_, a, _, b, k⟩ => let ⟨c, d⟩ := (aux_iff_lem_1301 _ _ _ _).1 k; ⟨c ▸ a, d ▸ b⟩, fun u => ⟨_, u.1, _, u.2, rfl⟩⟩
variable (e) in
def auxDef_1332 : aux_sym_5527 D.n × aux_sym_5527 D'.n →* aux_sym_5527 E.n :=
  MonoidHom.mk' (fun p => aux_sym_352 e p.1 p.2) fun p q => Units.ext (map_mul (aux_sym_6869 ℤ e) (p.1.1, p.2.1) (q.1.1, q.2.1))
variable (e) in
def subgroupDef_35 (Γ : Subgroup (aux_sym_5527 D.n)) (Γ' : Subgroup (aux_sym_5527 D'.n)) (Δ : Subgroup (aux_sym_5527 E.n)) : Prop :=
  ∀ γ, γ ∈ Δ ↔ ∃ α ∈ Γ, ∃ β ∈ Γ', γ = aux_sym_352 e α β

variable (h : auxDef_688 e)
include h
theorem aux_lem_18702 (a : E.aux_sym_7570 G (aux_sym_5035 e x y)) : D.aux_sym_7570 (aux_decl_375 e G) x :=
  ⟨((aux_iff_lem_1557 h x y).1 a.1).1, fun _ u _ v => let ⟨_, u⟩ := aux_lem_3240.1 u; let ⟨_, v⟩ := aux_lem_3240.1 v
    aux_lem_3240.2 ⟨_, (congrArg (· ∈ G) (aux_eq_lem_15649 h _ _ _ _)).mp (a.2.1 _ u _ v)⟩, aux_iff_lem_412.2 ⟨y, a.2.2⟩⟩
theorem aux_eq_lem_11792 (a : E.aux_sym_7570 G (aux_sym_5035 e x y)) : D'.aux_sym_5787 (aux_sym_6806 e G) y ∧ aux_sym_120 e x (E.aux_sym_179 G (aux_sym_5035 e x y)) = D'.aux_sym_179 (aux_sym_6806 e G) y := by
  obtain ⟨b, c⟩ := (aux_iff_lem_1557 h x y).1 a.1
  refine ⟨⟨c, fun s u t v => ?_, fun s u => aux_iff_lem_421.2 ?_⟩, Set.ext fun t => and_congr ((aux_iff_lem_1557 h x t).trans (and_iff_right b)) ?_⟩
  · have := a.2.1 _ (aux_iff_lem_1028.1 u) _ (aux_iff_lem_1028.1 v)
    rwa [aux_eq_lem_15649 h, mulVec_zero] at this
  · have : ad E.L ℝ _ *ᵥ _ ∈ _ := L.aux_lem_13239 a.2.1 _ a.2.2 _ (aux_iff_lem_421.1 (L.aux_sym_7515 u))
    rwa [aux_eq_lem_15649 h, mulVec_zero] at this
  · rw [aux_eq_lem_2964, sub_self, aux_iff_lem_421]
theorem aux_iff_lem_599 {a b} : aux_sym_5035 e a b ∈ E.pp (aux_sym_5035 e x y) ↔ a ∈ D.pp x ∧ b ∈ D'.pp y := by
  refine ⟨fun ⟨z, k⟩ => ?_, fun ⟨⟨s, u⟩, t, v⟩ => ⟨aux_sym_5035 e s t, u ▸ v ▸ aux_eq_lem_15649 h _ _ _ _⟩⟩
  obtain ⟨s, t, rfl⟩ := aux_sym_1815 e z
  obtain ⟨u, v⟩ := (aux_iff_lem_1301 _ _ _ _).1 ((aux_eq_lem_15649 h _ _ _ _).symm.trans k)
  exact ⟨⟨s, u⟩, t, v⟩
theorem aux_eq_lem_15062 (a : E.aux_sym_7570 G (aux_sym_5035 e x y)) : E.aux_sym_5355 G (aux_sym_5035 e x y) = D.aux_sym_5355 (aux_decl_375 e G) x + D'.aux_sym_5355 (aux_sym_6806 e G) y := by
  let Q := (aux_sym_4713 G ⊓ E.pp (aux_sym_5035 e x y)).comap (linearMapDef_122 ℝ e)
  have q : finrank ℝ ↥(aux_sym_4713 G ⊓ E.pp (aux_sym_5035 e x y)) = finrank ℝ Q := by
    rw [← Submodule.map_comap_eq_of_surjective (f := linearMapDef_122 ℝ e) (fun z => let ⟨s, t, k⟩ := aux_sym_1815 e z; ⟨(s, t), k.symm⟩)
      (aux_sym_4713 G ⊓ E.pp (aux_sym_5035 e x y))]
    exact (Submodule.equivMapOfInjective _ (fun p q k => Prod.ext ((aux_iff_lem_1301 _ _ _ _).1 k).1 ((aux_iff_lem_1301 _ _ _ _).1 k).2) Q).finrank_eq.symm
  have r := ((LinearMap.fst ℝ _ _).domRestrict Q).finrank_range_add_finrank_ker
  have r1 : Q.map (LinearMap.fst ℝ _ _) = aux_sym_4713 (aux_decl_375 e G) ⊓ D.pp x := by
    refine le_antisymm (fun _ ⟨p, u, k⟩ => k ▸ ⟨aux_iff_lem_412.2 ⟨_, u.1⟩, ((aux_iff_lem_599 h).1 u.2).1⟩) fun s u => ?_
    obtain ⟨t, v⟩ := aux_iff_lem_412.1 u.1
    have w : ad E.L ℝ _ *ᵥ ad E.L ℝ _ *ᵥ _ ∈ _ := L.aux_lem_13239 a.2.1 _ a.2.2 _ (L.aux_lem_13239 a.2.1 _ a.2.2 _ v)
    rw [aux_eq_lem_15649 h, aux_eq_lem_15649 h, L.aux_eq_lem_12914 (aux_lem_18702 h a).1 u.2] at w
    exact neg_mem_iff.1 ⟨(_, _), ⟨w, (aux_iff_lem_599 h).2 ⟨neg_mem u.2, _, rfl⟩⟩, rfl⟩
  have r2 : Q ⊓ LinearMap.ker (LinearMap.fst ℝ _ _) = (aux_sym_4713 (aux_sym_6806 e G) ⊓ D'.pp y).map (LinearMap.inr ℝ _ _) := by
    refine le_antisymm (fun ⟨s, t⟩ u => ?_) fun _ ⟨t, u, k⟩ => k ▸ ⟨⟨aux_iff_lem_421.1 u.1, (aux_iff_lem_599 h).2 ⟨zero_mem _, u.2⟩⟩, rfl⟩
    obtain rfl : s = 0 := u.2
    exact ⟨t, ⟨aux_iff_lem_421.2 u.1.1, ((aux_iff_lem_599 h).1 u.1.2).2⟩, rfl⟩
  rw [LinearMap.range_domRestrict, r1, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq Q,
    Submodule.map_comap_subtype, r2, ← (Submodule.equivMapOfInjective _ LinearMap.inr_injective _).finrank_eq, ← q,
    L.finrank_eq_lem_40 (L.aux_lem_4423 a), L.finrank_eq_lem_40 (L.aux_lem_4423 (aux_lem_18702 h a)), L.finrank_eq_lem_40 (aux_eq_lem_11792 h a).1] at r
  omega
theorem aux_le_lem_6047 (a : E.aux_sym_7570 G (aux_sym_5035 e x y)) : E.sd (aux_sym_5035 e x y) ≤ D.sd x + D'.aux_sym_5355 (aux_sym_6806 e G ⊓ D'.aux_decl_364 y) y := by
  obtain ⟨b, c⟩ := (aux_iff_lem_1557 h x y).1 a.1
  have k : E.aux_decl_364 (aux_sym_5035 e x y) ≤ ((D.aux_decl_364 x).prod (D'.aux_decl_364 y)).map (linearMapDef_122 ℚ e) := aux_le_lem_7911 ⟨a.1, by
    rintro _ ⟨p, u, rfl⟩ _ ⟨q, v, rfl⟩
    exact ⟨(_, _), ⟨(L.aux_lem_32166 b).2.1 _ u.1 _ v.1, (L.aux_lem_32166 c).2.1 _ u.2 _ v.2⟩, (aux_eq_lem_15649 h _ _ _ _).symm⟩,
    L.aux_lem_33201.2 fun φ => ⟨(_, _), ⟨L.aux_lem_33201.1 (L.aux_lem_32166 b).2.2 φ, L.aux_lem_33201.1 (L.aux_lem_32166 c).2.2 φ⟩, (eq_of_linear_map_lem_25 φ).symm⟩⟩
  have k' : ∀ s t, aux_sym_5035 e s t ∈ E.aux_decl_364 (aux_sym_5035 e x y) → s ∈ D.aux_decl_364 x ∧ t ∈ D'.aux_decl_364 y := fun s t u =>
    let ⟨_, v, w⟩ := k u; let ⟨aux_sym_3055, aux_sym_2416⟩ := (aux_iff_lem_1301 _ _ _ _).1 w; ⟨aux_sym_3055 ▸ v.1, aux_sym_2416 ▸ v.2⟩
  exact (aux_eq_lem_15062 h (L.aux_lem_32166 a.1)).le.trans (add_le_add (aux_le_lem_9829 fun s u => (aux_lem_3240.1 u).elim fun t w => (k' s t w).1)
    (aux_le_lem_9829 fun t u => ⟨aux_le_lem_7911 a u, (k' 0 t u).2⟩))

variable {Γ : Subgroup (aux_sym_5527 D.n)} {Γ' : Subgroup (aux_sym_5527 D'.n)} {Δ : Subgroup (aux_sym_5527 E.n)} (v : aux_sym_6649)
include v
theorem aux_lem_18236 : subgroupDef_35 e (D.aux_sym_5807 3) (D'.aux_sym_5807 3) (E.aux_sym_5807 3) := aux_iff_lem_81 h v.lv dvd_rfl
theorem aux_exists_lem_158 (a : AuxNs326 D.L D.y₀ Γ) (a' : AuxNs326 D'.L D'.y₀ Γ') : ∃ Δ, subgroupDef_35 e Γ Γ' Δ ∧ AuxNs326 E.L E.y₀ Δ := by
  obtain ⟨a, T, t, b⟩ := a
  obtain ⟨a', T', t', b'⟩ := a'
  obtain ⟨-, R, r, c⟩ := aux_sym_4329 v.lv ((v.aux_sym_9982 E).1 3 three_pos)
  refine ⟨(Γ.prod Γ').map (auxDef_1332 e), fun γ => ⟨fun ⟨p, u, k⟩ => ⟨_, u.1, _, u.2, k.symm⟩, fun ⟨α, u, β, w, k⟩ =>
    ⟨(α, β), ⟨u, w⟩, k.symm⟩⟩, fun _ ⟨p, u, k⟩ => k ▸ (aux_iff_lem_1739 h _ _).2 ⟨a _ u.1, a' _ u.2⟩, _,
    r.image2 (fun s p => s * auxDef_1332 e p) (t.prod t'), fun γ g => ?_⟩
  obtain ⟨s, u, k⟩ := c γ g
  obtain ⟨α, m, β, m', k⟩ := (aux_lem_18236 h v _).1 k
  obtain ⟨i, w, l⟩ := b α (aux_decl_416 v.lv m)
  obtain ⟨i', w', l'⟩ := b' β (aux_decl_416 v.lv m')
  refine ⟨_, ⟨s, u, (i, i'), ⟨w, w'⟩, rfl⟩, (i, i')⁻¹ * (α, β), ⟨l, l'⟩, ?_⟩
  rw [map_mul, map_inv, _root_.mul_inv_rev, mul_assoc, k]
  rfl

variable {𝓕 : Set (aux_sym_3583 D.n ℝ → ℂ)} {𝓕' : Set (aux_sym_3583 D'.n ℝ → ℂ)} {𝓖 : Set (aux_sym_3583 E.n ℝ → ℂ)} (g : subgroupDef_35 e Γ Γ' Δ)
  (a : AuxNs34 D Γ 𝓕) (a' : AuxNs34 D' Γ' 𝓕') (b : AuxNs34 E Δ 𝓖) {W : Set (aux_sym_3583 E.n ℝ)} {Z : Set (aux_sym_3583 D.n ℝ)} {V : Set (aux_sym_3583 D'.n ℝ)}
include g a' b
theorem aux_lem_25102 (w : aux_sym_9078.F.aux_sym_223 E.X 𝓖 W) (u : x ∈ D.X) : aux_sym_9078.F.aux_sym_223 D'.X 𝓕' (aux_sym_120 e x W) := by
  obtain ⟨c, d⟩ := aux_sym_9434.1 ((b.cl W).1 w).1
  refine (a'.cl _).2 ⟨aux_sym_9434.2 ⟨fun y t => ((aux_iff_lem_1557 h x y).1 (c t)).2, fun y t n => ?_⟩, of_subgroup_lem_10.2 fun β m y t => ?_⟩
  · obtain ⟨f, f1, f2, aux_sym_2616⟩ := d _ ((aux_iff_lem_1557 h x y).2 ⟨u, t⟩) n
    exact ⟨_, aux_mem_lem_982 h v.ch f1 u, f2, fun s k => aux_sym_2616 _ k⟩
  · have := b.aux_decl_130 w ((g _).2 ⟨1, one_mem _, β, m, rfl⟩) t
    rwa [aux_eq_lem_1239, aux_sym_324] at this
theorem aux_sym_110 (s : AuxNs5216 E.L E.y₀ Δ W) (f : aux_sym_9078.F.auxDef_14139 D'.X 𝓕' V) (l : V ⊆ aux_sym_120 e x W) (u : y ∈ V) :
    ∃ G, E.aux_sym_7570 G (aux_sym_5035 e x y) ∧ W = aux_sym_1032 Δ (E.aux_sym_179 G (aux_sym_5035 e x y)) ∧ V ⊆ aux_sym_1032 Γ' (D'.aux_sym_179 (aux_sym_6806 e G) y) := by
  obtain ⟨_, ⟨G, ⟨t, m, k⟩, rfl⟩, z⟩ := a'.gen V f _ ((to_countable {G | ∃ t, E.aux_sym_7570 G (aux_sym_5035 e x t) ∧
    W = aux_sym_1032 Δ (E.aux_sym_179 G (aux_sym_5035 e x t))}).image fun G => aux_sym_1032 Γ' (aux_sym_120 e x (aux_sym_108 E.L E.y₀ G))) (by
      rintro _ ⟨G, ⟨t, m, -⟩, rfl⟩
      simp only [(aux_lem_13982 m).2, (aux_eq_lem_11792 h m).2]
      exact (a'.aux_sym_4565 _ _ (aux_eq_lem_11792 h m).1).1.1) fun t w =>
    let ⟨G, m, k⟩ := b.aux_eq_lem_335 v s (l w); ⟨_, ⟨G, ⟨t, m, k⟩, rfl⟩, subset_of_subgroup_lem_4 _ _ ⟨m.1, m.2.2⟩⟩
  obtain ⟨β, i, r, w, rfl⟩ := z u
  have j := (g _).2 ⟨1, one_mem _, β, i, rfl⟩
  obtain ⟨G', c, d⟩ := aux_eq_lem_7843 v.lv (b.g1 j) m.2.1
  have o : ∀ r, aux_sym_5035 e x r ∈ aux_sym_108 E.L E.y₀ G → aux_sym_5035 e x (aux_sym_47 β r) ∈ aux_sym_108 E.L E.y₀ G' := fun r w =>
    d.le ⟨_, w, by rw [aux_eq_lem_1239, aux_sym_324]⟩
  have m' : E.aux_sym_7570 G' (aux_sym_5035 e x (aux_sym_47 β r)) := ⟨(o r w).1, c, (o r w).2⟩
  refine ⟨G', m', by rw [k, ← (aux_lem_13982 m').2, ← d, aux_eq_lem_8051 j, (aux_lem_13982 m).2], z.trans ?_⟩
  rw [← (aux_eq_lem_11792 h m').2, ← (aux_lem_13982 m').2]
  exact (aux_eq_lem_8051 i _).ge.trans (aux_subset_lem_64 fun _ ⟨r, w, k⟩ => k ▸ o r w)
include a
theorem aux_lem_17405 (z : aux_sym_9078.F.aux_sym_223 D.X 𝓕 Z) (w : aux_sym_9078.F.aux_sym_223 D'.X 𝓕' V) : aux_sym_9078.F.aux_sym_223 E.X 𝓖 (aux_sym_3409 e Z V) := by
  obtain ⟨c, d⟩ := aux_sym_9434.1 ((a.cl Z).1 z).1
  obtain ⟨c', d'⟩ := aux_sym_9434.1 ((a'.cl V).1 w).1
  refine (b.cl _).2 ⟨aux_sym_9434.2 ⟨fun _ ⟨x, s, y, t, k⟩ => k ▸ (aux_iff_lem_1557 h x y).2 ⟨c s, c' t⟩, fun p t n => ?_⟩,
    of_subgroup_lem_10.2 fun γ m _ ⟨x, s, y, t, k⟩ => ?_⟩
  · obtain ⟨x, y, rfl⟩ := aux_sym_1815 e p
    rcases not_and_or.1 (mt aux_sym_3611.2 n) with n | n
    · obtain ⟨f, f1, f2, aux_sym_2616⟩ := d x ((aux_iff_lem_1557 h x y).1 t).1 n
      exact ⟨_, mem_of_complex_lem_82 h v.ch f1, by rwa [aux_eq_lem_4363], fun _ ⟨r, s, _, _, k⟩ => by rw [k, aux_eq_lem_4363]; exact aux_sym_2616 r s⟩
    · obtain ⟨f, f1, f2, aux_sym_2616⟩ := d' y ((aux_iff_lem_1557 h x y).1 t).2 n
      exact ⟨_, mem_of_complex_lem_200 h v.ch f1, by rwa [aux_eq_lem_14707], fun _ ⟨_, _, r, s, k⟩ => by rw [k, aux_eq_lem_14707]; exact aux_sym_2616 r s⟩
  · obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    exact ⟨_, a.aux_decl_130 z i s, _, a'.aux_decl_130 w j t, k ▸ aux_eq_lem_1239 _ _ _ _⟩

end aux_sym_6671.aux_sym_9538
