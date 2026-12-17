import Proofs.MvPolynomial.MvpolyComplexDist
import Proofs.MvPolynomial.MvpolyMatrixFinrankSubset
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq31
import Proofs.Matrix.MatrixDetTraceLe15
import Proofs.MvPolynomial.MvpolyPolyMatrixLt6
import Proofs.Matrix.MatrixComplexFinset9
import Proofs.Matrix.MatrixSubmoduleLinearMapMem3
import Proofs.Matrix.MatrixDetLinearMapLe6

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.J
section
open aux_sym_6671 aux_sym_6671.L AuxNs1671.L AuxNs6218 Matrix Polynomial
open aux_sym_6671.aux_sym_2902.aux_sym_6279 (aux_sym_5035 linearMapDef_122 aux_sym_352 aux_eq_lem_1239 aux_iff_lem_81 aux_sym_1815 aux_iff_lem_1301 aux_eq_lem_7112 aux_eq_lem_15698 aux_iff_lem_1557)
open aux_sym_6671.aux_sym_2902.aux_sym_5562 (mono aux_sym_294)
open aux_sym_2832 (aux_sym_2836 aux_decl_215 AuxNs3229)
open aux_sym_4729.K (Sc aux_sym_5)
open aux_sym_4729.AuxNs4961 (auxDef_11365)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def aux_sym_5292 (D : AuxStruct54) (C : ℕ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.aux_sym_5807 3, ∀ U N, D.aux_sym_5787 U (aux_sym_47 γ y) → D.AuxNs313 U N → aux_sym_2902.AuxNs4273 U (C * N ^ 2)
theorem aux_lem_29783 {D : AuxStruct54} {b c : ℕ} (h : aux_sym_4729.auxDef_12768 D b) (k : aux_sym_4729.AuxNs3778 D b c) : aux_sym_5292 D c := fun y m => (h y m).imp fun _ u =>
  ⟨u.1, fun U N o d => by
    obtain ⟨v, p⟩ := aux_sym_2902.aux_exists_lem_143 d
    refine aux_sym_2902.aux_sym_463.aux_sym_5684 p o fun i => Submodule.subset_span ⟨(p.2 _).1, _, rfl, fun j => ?_⟩
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact_mod_cast k U _ N v u.2 o p j i⟩
def aux_sym_7888 {E E₂ : AuxStruct54} (e : Fin E.n ⊕ Fin E.n ≃ Fin E₂.n) (c : ℕ) : Prop := ∀ (N : ℕ) y y', aux_sym_2733 E N y y' → ∃ G, E₂.aux_sym_7570 G (aux_sym_5035 e y' y) ∧
  (∃ N' ≤ (N + 2) ^ c, E₂.AuxNs313 G N') ∧ ∀ w, E₂.aux_sym_7570 G (aux_sym_5035 e y' w) → w ∈ E.aux_sym_179 (E.aux_decl_364 y) y
theorem aux_lem_4652 (𝔰 : Sc) {E E₂ : AuxStruct54} {e : Fin E.n ⊕ Fin E.n ≃ Fin E₂.n} (q : aux_sym_2902.auxDef_688 e) (x : AuxStruct44) {c a b : ℕ} (R : aux_sym_5292 E c) (ha : auxDef_11365 E a)
    (hb : auxDef_11365 E₂ b) (aux_sym_7635 : aux_sym_4729.K.aux_sym_2733 𝔰 c 5) (aux_sym_4725 : aux_sym_4729.K.aux_sym_2733 𝔰 a 5) (aux_sym_5959 : aux_sym_4729.K.aux_sym_2733 𝔰 b 5) : ∃ k, aux_sym_4729.K.aux_sym_2733 𝔰 k 12 ∧ aux_sym_7888 e k := by
  obtain ⟨k, aux_sym_6145, hk⟩ : ∃ k, aux_sym_4729.K.aux_sym_2733 𝔰 k 12 ∧ ∀ N : ℕ, ((c * N ^ 2 + 2) ^ a + c * N ^ 2 + 2) ^ b ≤ (N + 2) ^ k :=
    ⟨((c * 2 ^ 2 + 2) ^ a + c * 2 ^ 2 + 2) ^ b, ⟨aux_sym_5 𝔰 _ _⟩, fun N => by
      have := (aux_sym_4729.aux_sym_7725.aux_lem_24334 (((C c * .X ^ 2 + 2) ^ a + C c * .X ^ 2 + 2) ^ b) N).le
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at this
      exact this⟩
  refine ⟨k, aux_sym_6145, ?_⟩
  rintro N y _ ⟨U, n, ⟨o, -⟩, hm, d, nN, η, hη, v, m, rfl⟩
  obtain ⟨γ, hγ, r⟩ := R y o.1
  have g := (((x.lv E 3).1 γ).1 hγ).1
  obtain ⟨o', t, -⟩ := aux_sym_122.aux_sym_79 x.lv x.aux_sym_6849 g o
  have s1 := mono (Y := c * N ^ 2) (r _ n o' (aux_sym_122.aux_lem_17073 g d)) (by gcongr; exact_mod_cast nN)
  obtain ⟨G, g1, g2, aux_sym_8244⟩ := aux_iff_lem_287 q o'.2.1 (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))
  have m' := t.le ⟨v, m, rfl⟩
  have ad : E₂.aux_sym_7570 G (aux_sym_5035 e (aux_sym_47 γ v) (aux_sym_47 γ y)) := ⟨(aux_iff_lem_1557 q _ _).2 ⟨m'.1, o'.1⟩, g1, (aux_sym_8244 _ _).2 ⟨o'.2.2, m'.2⟩⟩
  obtain ⟨N', nb, aux_sym_9054⟩ := (hb _ _ g2).1 _ (aux_lem_4423 ad)
  have p := (((x.lv E₂ 3).1 _).1 ((aux_iff_lem_81 q x.lv dvd_rfl _).2 ⟨_, mul_mem hη (inv_mem hγ), _, inv_mem hγ, rfl⟩)).1
  have e1 : aux_sym_47 (aux_sym_352 e (η * γ⁻¹) γ⁻¹) (aux_sym_5035 e (aux_sym_47 γ v) (aux_sym_47 γ y)) = aux_sym_5035 e (aux_sym_47 η v) y := by
    rw [aux_eq_lem_1239, ← aux_sym_122.aux_sym_10662, ← aux_sym_122.aux_sym_10662, inv_mul_cancel_right, inv_mul_cancel, aux_sym_122.aux_sym_324]
  have aux_sym_6544 := (aux_sym_122.aux_sym_79 x.lv x.aux_sym_6849 p (aux_lem_4423 ad)).1
  refine ⟨_, e1 ▸ ⟨aux_sym_6544.1, aux_sym_6544.2.1, aux_sym_122.aux_mem_lem_127 ad.2.2⟩, ⟨N', nb.trans (hk _), aux_sym_122.aux_lem_17073 p aux_sym_9054⟩, fun w u => ?_⟩
  have u1 := aux_sym_122.aux_mem_lem_127 (γ := (aux_sym_352 e (η * γ⁻¹) γ⁻¹)⁻¹) u.2.2
  have e2 : aux_sym_5035 e (aux_sym_47 η v) w = aux_sym_47 (aux_sym_352 e (η * γ⁻¹) γ⁻¹) (aux_sym_5035 e (aux_sym_47 γ v) (aux_sym_47 γ w)) := by
    rw [aux_eq_lem_1239, ← aux_sym_122.aux_sym_10662, ← aux_sym_122.aux_sym_10662, inv_mul_cancel_right, inv_mul_cancel, aux_sym_122.aux_sym_324]
  rw [aux_eq_lem_259, e2, ← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324] at u1
  have aux_sym_3055 := ((aux_iff_lem_1557 q _ _).1 u.1).2
  obtain ⟨w', aux_sym_2416, aux_sym_9490⟩ := t.ge (show aux_sym_47 γ w ∈ _ from ⟨aux_sym_122.aux_sym_7798 g aux_sym_3055, by simpa using sub_mem m'.2 ((aux_sym_8244 _ _).1 u1).2⟩)
  have := congrArg (aux_sym_47 γ⁻¹) aux_sym_9490
  rw [← aux_sym_122.aux_sym_10662, ← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324, aux_sym_122.aux_sym_324] at this
  exact aux_subset_lem_45 hm (this ▸ aux_sym_2416)
variable {g r : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r}
theorem aux_mem_lem_209 (𝔰 : Sc) (a : AuxStruct182) (l1 : finrankDef_40) (aux_sym_4960 : aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲) (x : AuxStruct44) (aux_sym_8424 : auxDef_6380) {B₂ : AuxNs6218 (g + g)}
    {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : aux_sym_2902.auxDef_688 e) {E₂ : AuxStruct54} {e₂ : Fin B.E.n ⊕ Fin B.E.n ≃ Fin E₂.n} {c c' N₀ : ℕ} (hc : aux_sym_7888 e₂ c)
    (aux_sym_8248 : AuxNs5875.auxDef_10299 r B B B₂ e e₂ c') (aux_sym_7584 : aux_sym_2832.AuxNs4273 𝔲 N₀) (aux_sym_7635 : aux_sym_4729.K.aux_sym_2733 𝔰 c 12) (aux_sym_4725 : aux_sym_4729.K.aux_sym_2733 𝔰 c' 3) (aux_sym_5959 : aux_sym_4729.K.aux_sym_2733 𝔰 N₀ 0) :
    ∃ k : ℕ, aux_sym_4729.K.aux_sym_2733 𝔰 k 17 ∧ ∀ (N : ℕ), ∀ s ∈ B.X r, ∀ p ∈ B.X r, aux_sym_2832.aux_sym_7288.auxDef_11161 𝔲 N s.1 p.1 → aux_sym_2733 B.E N (B.aux_decl_311 p) (B.aux_decl_311 s) →
      ∀ z ∈ aux_sym_179 (aux_decl_215 g 𝔲, ⊥) p, ∀ γ₁ γ, AuxNs3229 γ₁ → AuxNs3229 γ → ∀ δ₁ ∈ B.D.aux_sym_5807 3, ∀ δ ∈ B.D.aux_sym_5807 3,
        auxDef_1691 e 𝔲 (aux_sym_192 γ₁ δ₁ s) ((N + 2) ^ k) (aux_sym_192 γ δ z) := by
  have aux_sym_1524 := aux_sym_2832.aux_sym_3964.aux_iff_lem_524 (g := g) a.G a.l aux_sym_4960 aux_sym_7584 g r
  obtain ⟨k, aux_sym_6145, hk⟩ : ∃ k, aux_sym_4729.K.aux_sym_2733 𝔰 k 17 ∧ ∀ N : ℕ, ((N + 2) ^ c + 2) ^ c' + (N + N₀) ≤ (N + 2) ^ k :=
    ⟨((2 + 2) ^ c + 2) ^ c' + (2 + N₀), ⟨aux_sym_5 𝔰 _ _⟩, fun N => by
      simpa only [eval_add, eval_pow, eval_C, eval_X, eval_ofNat] using (aux_sym_4729.aux_sym_7725.aux_lem_24334 (((.X + 2) ^ c + 2) ^ c' + (.X + C N₀)) N).le⟩
  refine ⟨k, aux_sym_6145, ?_⟩
  rintro N s hs p hp ⟨𝔮, n, nN, a1, a2, a3⟩ h_step_654 z hz γ₁ γ i₁ i δ₁ d₁ δ d
  obtain ⟨G, g1, ⟨n', g2, aux_sym_8244⟩, aux_sym_10718⟩ := hc N _ _ h_step_654
  obtain ⟨U, u1, aux_sym_8753⟩ := aux_sym_8248 G
  obtain ⟨n₂, aux_sym_10939, u4⟩ := u1 _ _ (aux_lem_4423 g1) aux_sym_8244
  obtain ⟨𝔥, h1, h2⟩ := aux_sym_1524 𝔮 _ n a1 a2
  obtain ⟨aux_sym_7014, aux_sym_619, -⟩ := aux_lem_13670 a l1 aux_sym_4960 hp hz
  have aux_sym_8407 : aux_sym_7570 (𝔥, U) (aux_sym_4775 e s z) := (aux_sym_8753 𝔥 s z).2 ⟨(h2 _ hs.1 _ aux_sym_7014.1).2 ⟨p.1, ⟨hp.1, by simpa using neg_mem hz.1.2⟩, a1⟩,
    by rwa [sub_eq_zero.1 (aux_lem_2528.le hz.2.2)]⟩
  have aux_sym_6691 : aux_sym_1601 (B := B₂) (𝔥, U) ((N + 2) ^ k) := ⟨aux_sym_2832.aux_lem_21235 h1 (((Nat.add_le_add_right (by exact_mod_cast nN) _).trans le_add_self).trans (hk N)),
    n₂, ((aux_sym_10939.trans (by gcongr)).trans le_self_add).trans (hk N), u4⟩
  obtain ⟨γ₂, i₂, -, e1⟩ := (a.l.fld_172 g r g r).2.1 γ₁ γ i₁ i
  have e2 : ∀ w ∈ B.X r, aux_sym_192 γ₂ (aux_sym_352 e δ₁ δ) (aux_sym_4775 e s w) = aux_sym_4775 e (aux_sym_192 γ₁ δ₁ s) (aux_sym_192 γ δ w) := fun w h =>
    Prod.ext (e1 _ hs.1 _ h.1) (aux_eq_lem_1239 _ _ _ _)
  obtain ⟨_, -, -, -, t⟩ := (aux_sym_8424 _ (r + r) B₂).1 γ₂ i₂ _ ((aux_iff_lem_81 q x.lv dvd_rfl _).2 ⟨_, d₁, _, d, rfl⟩)
  obtain ⟨l, -, -, t1, t2⟩ := t (𝔥, U)
  have L := (l1 _ (r + r) B₂).2
  obtain ⟨n1, aux_sym_6544⟩ := (L _ _).1 aux_sym_8407
  obtain ⟨-, aux_sym_9222, aux_sym_8421, -⟩ := t2 _ n1
  refine ⟨l, e2 z aux_sym_7014 ▸ aux_sym_9222 aux_sym_8407, t1 _ aux_sym_6691, fun w h u => ?_⟩
  have aux_sym_3055 := (aux_eq_lem_825 aux_sym_8424 l1 aux_sym_4960 (aux_sym_2832.aux_lem_7420 a.l i) (inv_mem d) h).1
  have aux_sym_2416 := aux_lem_25809 a (aux_sym_2832.aux_lem_7420 a.l i) δ⁻¹ h
  rw [inv_inv, inv_inv] at aux_sym_2416
  obtain ⟨v, v1, v2⟩ := aux_sym_8421.ge ((((L _ _).1 (aux_sym_9222 aux_sym_8407)).2 _).2 u)
  have v3 := congrArg (aux_sym_192 γ₂⁻¹ (aux_sym_352 e δ₁ δ)⁻¹) v2
  rw [aux_lem_25809 a i₂ _ (((L _ _).2 n1).2.1 v1), ← aux_sym_2416, ← e2 _ aux_sym_3055, aux_lem_25809 a i₂ _ ⟨((a.l.fld_172 g r g r).1 _ _).1.2 ⟨hs.1, aux_sym_3055.1⟩,
    (aux_iff_lem_1557 q _ _).2 ⟨hs.2, aux_sym_3055.2⟩⟩] at v3
  obtain ⟨aux_sym_5719, aux_sym_3314⟩ := (aux_sym_8753 𝔥 s _).1 (v3 ▸ (aux_sym_6544 v).1 v1)
  obtain ⟨T, v6, h_step_35123⟩ := (h2 _ hs.1 _ aux_sym_3055.1).1 aux_sym_5719
  refine (aux_eq_lem_825 aux_sym_8424 l1 aux_sym_4960 i d aux_sym_7014).2.1.le ⟨_, aux_sym_619.ge ⟨⟨aux_sym_3055.1, ?_⟩, aux_sym_10718 _ aux_sym_3314⟩, aux_sym_2416⟩
  simpa [aux_sym_2974] using sub_mem (a3 _ (aux_sym_2832.aux_mem_lem_1481 _ hs.1) T v6.1 h_step_35123).2 (aux_sym_2832.aux_lem_27600 le_sup_right v6.2)
end

open aux_sym_6671 AuxNs1671.L AuxNs6218 MvPolynomial
open aux_sym_9078 (aux_sym_5591)
open aux_sym_2832 (AuxNs3229 aux_lem_5346)
open aux_sym_2832.N (aux_eq_lem_481)
open aux_sym_3620 (AuxNs781 AuxNs6792)
theorem mvpoly_complex_iff_lem_19 {α κ α' κ' : Type} {u : α' → MvPolynomial α ℂ} {w : κ' → MvPolynomial κ ℂ} {n k : ℕ} (hu : ∀ i, (u i).IsHomogeneous n)
    (hw : ∀ j, (w j).IsHomogeneous 1) {P : MvPolynomial (α' × κ') ℂ} (hP : P.IsHomogeneous k) : ∃ f : α × κ → MvPolynomial (α × κ) ℂ,
      (∀ c, (f c).IsHomogeneous ((n + 1) * k)) ∧ ∀ x y x' y', x ≠ 0 → y ≠ 0 → aux_sym_5591 (fun i => eval x (u i)) x' → aux_sym_5591 (fun j => eval y (w j)) y' →
        ((∀ c, eval (fun i => x i.1 * y i.2) (f c) = 0) ↔ eval (fun i => x' i.1 * y' i.2) P = 0) := by
  refine ⟨fun c => aeval (fun i => rename (·, c.2) (u i.1) * rename (Prod.mk c.1) (w i.2)) P,
    fun c => hP.aeval _ fun i => (hu _).rename_isHomogeneous.mul (hw _).rename_isHomogeneous, ?_⟩
  rintro x y _ _ x0 aux_sym_3129 ⟨s, s0, rfl⟩ ⟨t, t0, rfl⟩
  have e1 : ∀ c : α × κ, eval (fun i : α × κ => x i.1 * y i.2) (aeval (fun i => rename (·, c.2) (u i.1) * rename (Prod.mk c.1) (w i.2)) P) =
      (y c.2 ^ n * x c.1) ^ k * eval (fun i : α' × κ' => eval x (u i.1) * eval y (w i.2)) P := fun c => by
    rw [← aux_lem_5346 hP]
    refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (eval · P) (funext fun i => ?_))
    change eval (fun i : α × κ => x i.1 * y i.2) _ = _
    rw [map_mul, eval_rename, eval_rename, show (fun i : α × κ => x i.1 * y i.2) ∘ (·, c.2) = y c.2 • x from funext fun _ => mul_comm _ _,
      show (fun i : α × κ => x i.1 * y i.2) ∘ Prod.mk c.1 = x c.1 • y from rfl, aux_lem_5346 (hu _), aux_lem_5346 (hw _), Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : eval (fun i : α' × κ' => (s • fun i => eval x (u i)) i.1 * (t • fun j => eval y (w j)) i.2) P =
      (s * t) ^ k * eval (fun i : α' × κ' => eval x (u i.1) * eval y (w i.2)) P := by
    rw [← aux_lem_5346 hP]
    exact congrArg (eval · P) (funext fun i => mul_mul_mul_comm s (eval x (u i.1)) t (eval y (w i.2)))
  obtain ⟨⟨i, aux_sym_6817⟩, j, yj⟩ := And.intro (Function.ne_iff.1 x0) (Function.ne_iff.1 aux_sym_3129)
  rw [e2]
  simp only [e1]
  exact ⟨fun h => by rw [(mul_eq_zero.1 (h (i, j))).resolve_left (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ yj) aux_sym_6817)), mul_zero],
    fun h c => by rw [(mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (mul_ne_zero s0 t0)), mul_zero]⟩
variable {g r M : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r}
theorem aux_lem_8436 (Y : aux_sym_2832.B.aux_sym_190) (hM : 0 < M) (h2 : 2 ∣ M) (D : aux_sym_2832.AuxNs462 g r M 𝔲) {n : ℕ} (d : ∀ i, (D.α i).degree = n) {γ : aux_sym_9078.aux_sym_5458 (g + r)}
    (h : AuxNs3229 γ) : ∃ u : Fin D.n → MvPolynomial (aux_sym_2832.aux_sym_3063 g r M) ℂ, (∀ i, (u i).IsHomogeneous n) ∧
      ∀ T ∈ aux_sym_2832.aux_sym_10858 g r, aux_sym_5591 (fun i => eval (aux_sym_2832.co M T) (u i)) (D.θ (aux_sym_9078.aux_sym_47 γ.1 T)) := by
  obtain ⟨π, m, H⟩ := Y.complex_ne_zero_lem_47 hM h2 h
  refine ⟨fun i => aeval (fun k => C (aux_sym_9078.ex (m (k.1, π.symm k.2) / (4 * M))) * X (k.1, π.symm k.2)) (monomial (D.α i) (1 : ℂ)),
    fun i => by simpa only [one_mul] using (isHomogeneous_monomial (1 : ℂ) (d i)).aeval _ fun k => isHomogeneous_C_mul_X _ _, fun T hT => ?_⟩
  obtain ⟨s, s0, e⟩ := H T hT
  refine ⟨s ^ n, pow_ne_zero _ s0, funext fun i => ?_⟩
  have e' : aux_sym_2832.co M (aux_sym_9078.aux_sym_47 γ.1 T) = s • fun k => eval (aux_sym_2832.co M T) (C (aux_sym_9078.ex (m (k.1, π.symm k.2) / (4 * M))) * X (k.1, π.symm k.2)) :=
    funext fun k => by
      have := e (k.1, π.symm k.2)
      simp only [Equiv.apply_symm_apply] at this
      refine this.trans ?_
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, eval_C, eval_X, mul_assoc]
  rw [← aux_sym_2832.aux_sym_3964.aux_eq_lem_7111, e']
  exact (aux_lem_5346 (isHomogeneous_monomial (1 : ℂ) (d i)) _ _).trans (congrArg (s ^ n * ·) (eval₂Hom_bind₁ _ _ _ _).symm)
theorem mvpoly_complex_mem_lem_8 (cn : aux_sym_10665.auxDef_10560) (h_step_5116 : aux_sym_10665.subalgebraComplexDef_3) {D : AuxStruct54} {k m : ℕ} {θ : aux_sym_3583 D.n ℝ → Fin m → ℂ} (bs : aux_sym_2962.AuxStruct50 M k θ) {δ : aux_sym_5527 D.n}
    (h : aux_sym_6671.auxDef_4889 D.L D.y₀ δ) : ∃ w : Fin m → MvPolynomial (Fin m) ℂ, (∀ j, (w j).IsHomogeneous 1) ∧
      ∀ y ∈ D.X, aux_sym_5591 (fun j => eval (θ y) (w j)) (θ (aux_sym_47 δ y)) := by
  choose w aux_sym_3055 aux_sym_2416 using fun j => bs.2.2.2.2 1 (aux_sym_10665.aux_sym_120 D δ k (θ · j)) (by rw [mul_one]; exact ((h_step_5116 D).2.2 δ k _ h).2.1 M (bs.2.2.1 j))
  refine ⟨w, aux_sym_3055, fun y m => ⟨_, pow_ne_zero k (aux_sym_10665.P.aux_sym_8275 cn h m).1, funext fun j => ?_⟩⟩
  rw [Pi.smul_apply, smul_eq_mul, ← aux_sym_2416 j y m, aux_sym_10665.aux_sym_120, mul_div_cancel₀ _ (pow_ne_zero k (aux_sym_10665.P.aux_sym_8275 cn h m).1)]
theorem complex_lem_164 (a : AuxStruct182) (x₀ : AuxStruct44) (aux_sym_8424 : auxDef_6380) (l1 : finrankDef_40) (h_step_5116 : aux_sym_10665.subalgebraComplexDef_3) (hM : 0 < M) (h2 : 2 ∣ M) {𝒯} (aux_sym_9404 : aux_sym_2832.DetComplexDerivStruct g r M 𝒯)
    (D : aux_sym_2832.AuxNs462 g r M 𝔲) {k₀ m R d : ℕ} {θ : aux_sym_3583 B.D.n ℝ → Fin m → ℂ} (bs : aux_sym_2962.AuxStruct50 M k₀ θ) (d1 : ∀ i, (D.α i).degree ≤ R) {V}
    (hV : AuxNs6792 (B.X r) (aux_sym_2838 D.θ θ) Set.univ R V) (d2 : 4 * M ≤ d) (d3 : (R + 1) * R ≤ d) (γ) (i : AuxNs3229 γ) (δ) (j : δ ∈ B.D.aux_sym_5807 3)
    (Z : aux_sym_2832.aux_sym_4509 g r M 𝔲) (aux_sym_5663 : ∀ i, (Z.β' i).degree = 4 * M) : ∃ (β : Type) (f : β → MvPolynomial (aux_sym_2832.aux_sym_3063 g r M × Fin m) ℂ),
      (∀ k, AuxNs781 Set.univ d (f k)) ∧ ∀ z ∈ B.X r, (∀ k, eval (aux_sym_2838 (aux_sym_2832.co M) θ z) (f k) = 0) ↔ z ∈ aux_sym_192 γ δ '' V ∧ z.1 ∈ Z.Z := by
  obtain ⟨𝒢, h1, rfl⟩ := hV
  obtain ⟨n, n1, aux_sym_6544⟩ : ∃ n ≤ R, ∀ i, (D.α i).degree = n := by
    rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
    exacts [⟨0, R.zero_le, isEmptyElim⟩, ⟨_, d1 i, fun j => (D.hom j i).1⟩]
  choose k aux_sym_5336 aux_sym_5555 using fun P : 𝒢 => (h1 P.1 P.2).1
  obtain ⟨u, u1, aux_sym_8753⟩ := aux_lem_8436 (aux_sym_2832.aux_sym_3964.aux_decl_285 a.G a.l a.b) hM h2 D aux_sym_6544 (aux_sym_2832.aux_lem_7420 a.l i)
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := mvpoly_complex_mem_lem_8 x₀.cone h_step_5116 bs (((x₀.lv B.D 3).1 _).1 (inv_mem j)).1
  choose f f1 f2 using fun P : 𝒢 => mvpoly_complex_iff_lem_19 u1 aux_sym_3055 (aux_sym_5555 P)
  have aux_sym_9215 := fun n => (isHomogeneous_monomial (1 : ℂ) (Z.deg n)).sub (isHomogeneous_monomial 1 rfl)
  refine ⟨_, Sum.elim (fun c : 𝒢 × _ => f c.1 c.2) fun c : _ × Fin m => rename (·, c.2) (monomial (Z.β c.1) 1 - monomial (Z.β' c.1) 1),
    ?_, fun z h => ?_⟩
  · rintro (c | c)
    exacts [⟨⟨_, (Nat.mul_le_mul (Nat.succ_le_succ n1) (aux_sym_5336 c.1)).trans d3, f1 _ _⟩, fun _ => trivial⟩,
      ⟨⟨_, (aux_sym_5663 c.1).trans_le d2, (aux_sym_9215 c.1).rename_isHomogeneous⟩, fun _ => trivial⟩]
  obtain ⟨h_step_53088, hb, -⟩ := bs.1
  have e := aux_lem_25809 a (aux_sym_2832.aux_lem_7420 a.l i) δ⁻¹ h
  rw [inv_inv, inv_inv] at e
  have aux_sym_2616 : ∀ P, (∀ c, eval (aux_sym_2838 (aux_sym_2832.co M) θ z) (f P c) = 0) ↔ eval (aux_sym_2838 D.θ θ (aux_sym_192 γ⁻¹ δ⁻¹ z)) P.1 = 0 := fun P => f2 P _ _ _ _
    (let ⟨_, v⟩ := (aux_sym_9404.off _ h.1).2 none; Function.ne_iff.2 ⟨_, v⟩) (hb.model.ne _ h.2) (aux_sym_8753 _ h.1) (aux_sym_2416 _ h.2)
  have h_step_20990 : ∀ j, aux_sym_2838 (aux_sym_2832.co M) θ z ∘ (·, j) = θ z.2 j • aux_sym_2832.co M z.1 := fun j => funext fun _ => mul_comm _ _
  obtain ⟨j₀, h_step_28263⟩ := Function.ne_iff.1 (hb.model.ne _ h.2)
  refine Sum.forall.trans (and_congr (Prod.forall.trans ((forall_congr' aux_sym_2616).trans ⟨fun v => ⟨_, ⟨(aux_eq_lem_825 aux_sym_8424 l1 D.symm (aux_sym_2832.aux_lem_7420 a.l i)
    (inv_mem j) h).1, fun P c => v ⟨P, c⟩⟩, e⟩, ?_⟩)) ⟨fun v => ⟨h.1, funext fun n => ?_⟩, fun v c => ?_⟩)
  · rintro ⟨z', v, rfl⟩ P
    rw [aux_lem_25809 a i δ v.1]
    exact v.2 P.1 P.2
  · have := v (n, j₀)
    rw [Sum.elim_inr, eval_rename, h_step_20990, aux_lem_5346 (aux_sym_9215 _), map_sub, ← aux_eq_lem_481, ← aux_eq_lem_481] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ h_step_28263))
  · rw [Sum.elim_inr, eval_rename, h_step_20990, aux_lem_5346 (aux_sym_9215 _), map_sub, ← aux_eq_lem_481, ← aux_eq_lem_481, v.2, sub_self, mul_zero]
end AuxNs1671.J
