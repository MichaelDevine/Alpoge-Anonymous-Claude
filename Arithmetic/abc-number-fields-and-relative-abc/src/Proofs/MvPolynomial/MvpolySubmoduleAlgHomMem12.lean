import Proofs.WittVector.WittMvpolySubmoduleDefs6
import Proofs.WittVector.WittMvpolySubmoduleMem26
import Proofs.WittVector.WittMvpolySubmodule98

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs793
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10058
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxNs1013
open aux_sym_5167.V.aux_sym_309.AuxNs3557

variable {p : ℕ} [Fact p.Prime]

theorem aux_mem_lem_2213 {ι : Type} {n : ℕ} (hn : 0 < n) (l : ι) :
    aux_sym_2528 p (fun _ : ι => n) (aux_sym_7932 p) (X l) ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using mvpoly_mem_lem_6 (p := p) (K := aux_sym_7932 p) m
      (X l : MvPolynomial ι (aux_sym_7932 p)) 1 1 zero_le_one
    fun _ _ => le_rfl

theorem coeff_mem_of_mvpoly_lem_6 {α : Type} {n N : ℕ} (hn : 0 < n) (den : MvPolynomial α (AuxNs265 p))
    (hN : den.totalDegree ≤ N) :
    (wittMvpolyRingHomDef p (aux_sym_7932 p) (aux_sym_3790 p (fun _ : α => n) (aux_sym_7932 p)) den).coeff 0 ^ p ^ (n - 1) ∈
      submoduleDef_45 p (fun _ : α => n) (aux_sym_7932 p) 1 N := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := witt_eval_of_mvpoly_lem_4 (p := p) (K := aux_sym_7932 p) m (id : α → α) den
  rw [rename_id, coeff_eq_of_witt_lem_30] at h
  rw [Nat.add_sub_cancel, wittMvpolyRingHomDef, MvPolynomial.algebraMap_eq, coe_eval₂Hom]
  simp only [id_eq, AlgHom.id_apply] at h
  rw [h]
  refine aux_sym_5167.V.aux_sym_309.AuxNs2723.aux_sym_3449
      (mvpoly_mem_lem_6 (p := p) (K := aux_sym_7932 p) m
    (map (wittRingHomDef_5 (aux_sym_7932 p) m) den) 1 1 zero_le_one fun _ _ => le_rfl) ?_
  rw [one_mul]
  exact_mod_cast (mvpoly_le_of_ring_hom_lem_4 _ den).trans hN

theorem aux_mem_lem_955 {ι : Type} {n : ℕ} {ω : ι → ℝ} {t₀ c : ℝ} {A : AuxNs536 (aux_sym_7932 p) n ι} (h₀ : 0 ≤ t₀)
    (hω : ∀ l, ω l ≤ t₀) (h : A ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 c) : A ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω (t₀ * c) := by
  refine aux_sym_6919.2 fun a ha => (aux_lem_31732 hω a).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (aux_sym_6919.1 h a ha) h₀)
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

end AuxNs1013

namespace AuxStruct29
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : AuxStruct29 p α β κ)

open aux_sym_5167.aux_sym_10678.AuxNs2143 (mem_of_submodule_lem_71 mem_of_submodule_lem_53 aux_mem_lem_2416)
open aux_sym_5167.V.aux_sym_309.AuxNs2723 (aux_sym_3449 prod_mem_lem_11)

private theorem submodule_prod_mem_lem {w : ℝ} : ∀ {L : ℕ} (x : Fin L → AuxNs536 (aux_sym_7932 p) D.n (α ⊕ β)),
    (∀ i, D.algHomDef_22 (x i) ∈ D.aux_decl_369 w) → D.algHomDef_22 (∏ i, x i) ∈ D.aux_decl_369 (L * w)
  | 0, _, _ => by simpa using D.aux_mem_lem_2571
  | L + 1, x, hx => by
    rw [Fin.prod_univ_succ, map_mul]
    refine D.aux_le_lem_24 (le_of_eq (by push_cast; ring))
        (D.aux_le_lem_8420 _ _ (Submodule.mul_mem_mul (hx 0)
      (submodule_prod_mem_lem (fun i => x i.succ) fun i => hx i.succ)))

private theorem mem_of_submodule_lem_26 {M : Submodule (aux_sym_7932 p) D.Field} {a b : ℝ} {x y : D.Field}
    (hx : x ∈ M * D.aux_decl_369 a)
    (hy : y ∈ D.aux_decl_369 b) : x * y ∈ M * D.aux_decl_369 (a + b) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact (mul_le_mul' le_rfl (D.aux_le_lem_8420 a b) : _ ≤ _) h

private theorem mem_of_submodule_lem_30 {M : Submodule (aux_sym_7932 p) D.Field} {m : ℕ} {a b : ℝ}
    {x y : D.Field}
    (hx : x ∈ M * D.aux_decl_369 a) (hy : y ∈ M ^ m * D.aux_decl_369 b) : x * y ∈ M ^ (m + 1) * D.aux_decl_369 (a + b) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm, ← pow_succ'] at h
  exact (mul_le_mul' le_rfl (D.aux_le_lem_8420 a b) : _ ≤ _) h

private theorem submodule_le_lem_30 {M : Submodule (aux_sym_7932 p) D.Field} {c : ℝ} (h : M ≤ D.aux_decl_369 c) :
    ∀ m : ℕ, M ^ m ≤ D.aux_decl_369 (m * c)
  | 0 => by simpa using Submodule.one_le.2 D.aux_mem_lem_2571
  | m + 1 => by
    rw [pow_succ]
    exact (mul_le_mul' (submodule_le_lem_30 h m) h).trans ((D.aux_le_lem_8420 _ _).trans
      (D.aux_le_lem_24 (le_of_eq (by push_cast; ring))))

private theorem prod_lem_72 (M : Submodule (aux_sym_7932 p) D.Field) {k w : ℝ} (u : AuxNs536 (aux_sym_7932 p) D.n (α ⊕ β))
    (hu : u ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 1) : ∀ (L : ℕ) (r v : Fin L → AuxNs536 (aux_sym_7932 p) D.n (α ⊕ β)),
    (∀ i, r i ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 k) → (∀ i, v i ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (k + 1)) →
    (∀ i, D.algHomDef_22 (u * r i + v i) ∈ D.aux_decl_369 w) → (∀ i, D.algHomDef_22 (u * r i) ∈ D.aux_decl_369 w) →
    (∀ i, D.algHomDef_22 (v i) ∈ M * D.aux_decl_369 w) → ∀ e m : ℕ, e + m = L →
    ∃ W ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (L * (k + 1) - e),
      D.algHomDef_22 (∏ i, (u * r i + v i) - u ^ e * W) ∈ M ^ m * D.aux_decl_369 (L * w) := by
  intro L
  induction L with
  | zero =>
    intro r v _ _ _ _ _ e m h
    obtain ⟨rfl, rfl⟩ : e = 0 ∧ m = 0 := by omega
    exact ⟨1, aux_mem_lem_2416 (by simp), by simp⟩
  | succ L ih =>
    intro r v hr aux_sym_6589 hx aux_sym_9599 h_step_12914 e m h
    have hx' : ∀ i, u * r i + v i ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (k + 1) := fun i =>
      add_mem (aux_sym_3449 (aux_sym_3570 hu (hr i)) (by linarith)) (aux_sym_6589 i)
    rcases e with _ | e
    · refine ⟨∏ i, (u * r i + v i), ?_, by simp⟩
      have := prod_mem_lem_11 (fun i => u * r i + v i) hx'
      simpa using this
    rcases m with _ | m
    · refine ⟨0, zero_mem _, ?_⟩
      rw [mul_zero, sub_zero, pow_zero, one_mul]
      exact D.submodule_prod_mem_lem _ hx
    obtain ⟨W₁, hW₁, h₁⟩ := ih (fun i => r i.succ) (fun i => v i.succ) (fun i => hr _)
        (fun i => aux_sym_6589 _)
      (fun i => hx _) (fun i => aux_sym_9599 _) (fun i => h_step_12914 _) e (m + 1) (by omega)
    obtain ⟨W₂, hW₂, h₂⟩ := ih (fun i => r i.succ) (fun i => v i.succ) (fun i => hr _)
        (fun i => aux_sym_6589 _)
      (fun i => hx _) (fun i => aux_sym_9599 _) (fun i => h_step_12914 _) (e + 1) m (by omega)
    refine ⟨r 0 * W₁ + v 0 * W₂, add_mem ?_ ?_, ?_⟩
    · exact aux_sym_3449 (aux_sym_3570 (hr 0) hW₁) (by push_cast; linarith)
    · exact aux_sym_3449 (aux_sym_3570 (aux_sym_6589 0) hW₂) (by push_cast; linarith)
    have e1 : ∏ i, (u * r i + v i) - u ^ (e + 1) * (r 0 * W₁ + v 0 * W₂) =
        (∏ i : Fin L, (u * r i.succ + v i.succ) - u ^ e * W₁) * (u * r 0) +
          v 0 * (∏ i : Fin L, (u * r i.succ + v i.succ) - u ^ (e + 1) * W₂) := by
      rw [Fin.prod_univ_succ]
      ring
    rw [e1, map_add]
    refine add_mem ?_ ?_
    · rw [map_mul D.algHomDef_22 _ (u * r 0)]
      exact (mul_le_mul' le_rfl (D.aux_le_lem_24 (le_of_eq (by push_cast; ring))) : _ ≤ _)
        (D.mem_of_submodule_lem_26 h₁ (aux_sym_9599 0))
    · rw [map_mul D.algHomDef_22 (v 0)]
      exact (mul_le_mul' le_rfl (D.aux_le_lem_24 (le_of_eq (by push_cast; ring))) : _ ≤ _)
        (D.mem_of_submodule_lem_30 (h_step_12914 0) h₂)

private theorem aux_sym_9480 {n N T c aux_sym_9577 : ℕ} (hT : 1 ≤ T) (hB0 : aux_sym_9577 ≤ T)
    (hc : 4 * (n + 1) * (n * N + 1) * T + n * N + N + 1 ≤ c) :
    1 ≤ (n * N + 1) * T ∧ 2 * ((n * N + 1) * T) ≤ c ∧ n * aux_sym_9577 * N ≤ (n * N + 1) * T ∧
      n * T - n * aux_sym_9577 + (n * aux_sym_9577 + n * (2 * ((n * N + 1) * T) - 1)) ≤ c ∧
      2 * ((n * N + 1) * T) + n * N * (2 * ((n * N + 1) * T)) + (n * T - n * aux_sym_9577) * N ≤ 2 * c ^ 2 ∧
      c ^ 2 + n * (2 * ((n * N + 1) * T)) * N ≤ 2 * c ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, s = n * N + 1 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = s * T := ⟨_, rfl⟩
  rw [← hs, mul_assoc (4 * (n + 1)), ← hX] at hc
  rw [← hs, ← hX]
  have hs1 : 1 ≤ s := by omega
  have h_step_1003 : T ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_left _ hs1
  have h_step_18188 : s ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_right _ hT
  have h4 : 4 * (n + 1) * X = 4 * (n * X) + 4 * X := by ring
  have hnB : n * aux_sym_9577 ≤ n * T := Nat.mul_le_mul_left _ hB0
  have h_step_29166 : n * T ≤ n * X := Nat.mul_le_mul_left _ h_step_1003
  have hnN : n * N < s := by omega
  have hNX : n * N * X ≤ s * X := Nat.mul_le_mul_right _ hnN.le
  have h3 : n * aux_sym_9577 * N ≤ X := by
    calc n * aux_sym_9577 * N ≤ n * T * N := Nat.mul_le_mul_right _ hnB
      _ = n * N * T := by ring
      _ ≤ s * T := Nat.mul_le_mul_right _ hnN.le
      _ = X := hX.symm
  have hn2 : n * (2 * X - 1) ≤ 2 * (n * X) := by
    rw [Nat.mul_sub, mul_one]
    have : n * (2 * X) = 2 * (n * X) := by ring
    omega
  have hcc : 16 * (s * X) ≤ c * c := by
    have := Nat.mul_le_mul (show 4 * X ≤ c by omega) (show 4 * s ≤ c by omega)
    nlinarith
  have h_step_54406 : X ≤ s * X := Nat.le_mul_of_pos_left _ hs1
  have h_step_37502 : (n * T - n * aux_sym_9577) * N ≤ X := by
    calc (n * T - n * aux_sym_9577) * N ≤ n * T * N := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = n * N * T := by ring
      _ ≤ s * T := Nat.mul_le_mul_right _ hnN.le
      _ = X := hX.symm
  have e1 : n * N * (2 * X) = 2 * (n * N * X) := by ring
  have e2 : n * (2 * X) * N = 2 * (n * N * X) := by ring
  rw [sq]
  refine ⟨by rw [hX]; exact Nat.mul_le_mul hs1 hT, by omega, h3, by omega, by omega, by omega⟩

private theorem mem_of_submodule_lem_73 (𝒞 : ℕ → Submodule (aux_sym_7932 p) D.Field)
    (h𝒞 : D.submodule_aux_3 𝒞) {a : ℕ}
    (ha : a < D.len) (h_step_3455 : D.AuxNs4199 𝒞 a) {d : ℕ} (hd : d ≤ D.auxDef_2926)
    {A : AuxNs536 (aux_sym_7932 p) D.n (α ⊕ β)}
    (hA : A ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 d)
    (hy : D.algHomDef_22 A ∈ (𝒞 a ⊔ D.aux_decl_31) ^ ((D.H + 2) ^ a) * D.aux_decl_369 (D.aux_sym_9082 a)) :
    D.algHomDef_34 (D.T A) ∈ D.aux_sym_8607 (3 * a + 1) := by
  have hn := D.aux_sym_974
  have aux_sym_3375 := D.aux_sym_6574 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective
  obtain ⟨aux_sym_9577, hB0⟩ : ∃ aux_sym_9577, aux_sym_9577 = (D.H + 2) ^ a * ((D.N + 1) * D.k) + D.aux_sym_9082 a := ⟨_, rfl⟩
  have h_step_42811 : aux_sym_9577 ≤ D.auxDef_2926 := by rw [hB0]; have := D.aux_le_lem_8944 ha.le; omega
  have htop : 1 ≤ D.auxDef_2926 := by
    have : 0 < D.auxDef_2926 := by unfold auxDef_2926 aux_decl_97; positivity
    omega
  have hc := D.aux_le_lem_9225
  have hq : 4 * (D.n + 1) * (D.n * D.N + 1) * D.auxDef_2926 + D.n * D.N + D.N + 1 ≤ D.c :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < D.t + 1)) hc
  obtain ⟨hb1, hbc, heN, h_step_7328, hK1, hK2⟩ := aux_sym_9480 htop h_step_42811 hq
  obtain ⟨b, hb⟩ : ∃ b, b = (D.n * D.N + 1) * D.auxDef_2926 := ⟨_, rfl⟩
  rw [← hb] at hb1 hbc heN h_step_7328 hK1 hK2
  have h_step_2421 : D.c ≤ D.k' := le_trans (Nat.le_self_pow (by norm_num) _) D.fld_2196
  have h_step_44532 : D.auxDef_2926 ≤ b := by rw [hb]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h_step_7610 : 𝒞 a ≤ D.aux_decl_369 D.k := by
    rcases a with _ | a
    · rw [h𝒞.1]; exact bot_le
    · exact (h𝒞.2.1 a (by omega)).1
  have h_step_47642 : (D.k : ℝ) ≤ ((D.N + 1) * D.k : ℕ) := by
    exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h_step_35146 : ((D.N * D.k : ℕ) : ℝ) ≤ ((D.N + 1) * D.k : ℕ) := by
    exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h_step_37867 : 𝒞 a ⊔ D.aux_decl_31 ≤ D.aux_decl_369 ((D.N + 1) * D.k : ℕ) :=
    sup_le (h_step_7610.trans (D.aux_le_lem_24 h_step_47642)) (D.aux_le_lem_990.trans (D.aux_le_lem_24 h_step_35146))
  have h_step_17361 : D.algHomDef_22 A ∈ D.aux_decl_369 aux_sym_9577 := by
    have := (mul_le_mul' (D.submodule_le_lem_30 h_step_37867 _) le_rfl : _ ≤ _) hy
    exact D.aux_le_lem_24 (le_of_eq (by rw [hB0]; push_cast; ring)) (D.aux_le_lem_8420 _ _ this)
  obtain ⟨aux_sym_9284, h_step_17208, h_step_8750⟩ := D.aux_lem_4706 h_step_17361
  have h_step_41880 : D.n * aux_sym_9577 ≤ D.auxDef_9520 := Nat.mul_le_mul_left _ h_step_42811
  have aux_sym_6778 := D.transfer (b := b) (e := D.n * aux_sym_9577) hb1 (hbc.trans (by nlinarith [h_step_2421])) heN
    (aux_sym_3449 hA (by exact_mod_cast hd.trans h_step_44532))
    (aux_sym_3449 h_step_17208 (by rw [hb]; exact_mod_cast Nat.mul_le_mul_left _ h_step_42811)) h_step_8750.symm
  have hQ := h_step_3455 _ hy (aux_sym_9284 * D.coeffDef_34 ^ (D.auxDef_9520 - D.n * aux_sym_9577)) (by
    rw [map_mul, h_step_8750, map_pow]
    conv_rhs => rw [← Nat.add_sub_cancel' h_step_41880, pow_add]
    ring)
  have h_step_30822 : D.aux_sym_8958 D.coeffDef_34 ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 D.N :=
    (D.aux_sym_6574 _ (Sum.inl_injective.comp Sum.inl_injective)).1 1 D.N _
      (by rw [Pi.one_comp]; exact AuxNs1013.coeff_mem_of_mvpoly_lem_6 hn D.den D.mvpoly_fld_7)
  have hE : D.aux_sym_8958 D.coeffDef_34 ^ ((D.auxDef_9520 - D.n * aux_sym_9577) + (D.n * aux_sym_9577 + D.n * (2 * b - 1))) *
      D.algHomDef_34 (D.T A) ∈ (D.aux_sym_8607 (3 * a) ⊔ D.submoduleDef_32) * submoduleDef_45 p _ (aux_sym_7932 p) 1
          ((2 * D.c ^ 2 : ℕ) : ℝ) := by
    have e2 : D.aux_sym_8958 D.coeffDef_34 ^ ((D.auxDef_9520 - D.n * aux_sym_9577) + (D.n * aux_sym_9577 + D.n * (2 * b - 1))) *
        D.algHomDef_34 (D.T A) = (D.aux_sym_8958 D.coeffDef_34 ^ (D.n * aux_sym_9577 + D.n * (2 * b - 1)) * D.algHomDef_34
            (D.T A) -
          D.aux_sym_8958 D.coeffDef_34 ^ (D.n * (2 * b)) * D.aux_sym_8958 aux_sym_9284) * D.aux_sym_8958
              D.coeffDef_34 ^ (D.auxDef_9520 - D.n * aux_sym_9577) +
        D.aux_sym_8958 (aux_sym_9284 * D.coeffDef_34 ^ (D.auxDef_9520 - D.n * aux_sym_9577)) * D.aux_sym_8958
            D.coeffDef_34 ^ (D.n * (2 * b)) := by
      rw [map_mul, map_pow]
      ring
    rw [e2]
    refine add_mem (mem_of_submodule_lem_71 le_sup_right ?_
      (aux_sym_5167.V.aux_sym_309.AuxNs2723.mem_of_submodule_lem_61 aux_sym_6778 (aux_mem_lem_1507 h_step_30822 _)))
      (mem_of_submodule_lem_71 le_rfl ?_ (aux_sym_5167.V.aux_sym_309.AuxNs2723.mem_of_submodule_lem_61 hQ
          (aux_mem_lem_1507 h_step_30822 _)))
    · rw [auxDef_9520]; exact_mod_cast hK1
    · exact_mod_cast hK2
  have hdc : d + (D.n * D.N + D.N + 1) ≤ D.c := by
    have : D.auxDef_2926 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.auxDef_2926 :=
        Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hBc : D.algHomDef_34 (D.T A) ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 D.c := by
    have h1 := D.aux_sym_1176 1 1 _ A zero_le_one (fun _ => by simp) hA
    refine aux_sym_3449 (aux_sym_3375.1 1 _ _ (by rw [Pi.one_comp]; exact h1)) ?_
    rw [one_mul]; exact_mod_cast hdc
  have h_step_10698 : D.algHomDef_34 (D.T A) ∈ submoduleDef_45 p _ (aux_sym_7932 p) D.τ D.c := by
    have h0 := AuxNs1013.aux_mem_lem_955 (ω := D.τ ∘ Sum.inl) (Nat.cast_nonneg D.t)
        (fun l => (D.fld_854 _).2) hA
    have h1 := D.aux_sym_1176 (D.τ ∘ Sum.inl) D.t _ A (Nat.cast_nonneg _) (fun l => D.fld_854 _) h0
    refine aux_sym_3449 (aux_sym_3375.1 D.τ _ _ h1) ?_
    have h2 : D.t * (d + (D.n * D.N + D.N + 1)) ≤ D.c := by
      have : D.t * (d + (D.n * D.N + D.N + 1)) ≤
          (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.auxDef_2926 + D.n * D.N + D.N + 1) := by
        have : D.auxDef_2926 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.auxDef_2926 :=
            Nat.le_mul_of_pos_left _ (by positivity)
        exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
      omega
    have h3 : ((D.t * (d + (D.n * D.N + D.N + 1)) : ℕ) : ℝ) ≤ D.c := by exact_mod_cast h2
    push_cast at h3 ⊢
    linarith
  exact D.aux_mem_lem_1223 (j := 3 * a) (by omega)
      (by rw [auxDef_9520]; exact h_step_7328) le_rfl hBc h_step_10698 hE

theorem prod_mem_of_submodule_lem_4 (𝒞 : ℕ → Submodule (aux_sym_7932 p) D.Field) (h𝒞 : D.submodule_aux_3 𝒞) {a : ℕ}
    (ha : a < D.len)
    (h_step_3455 : D.AuxNs4199 𝒞 a) (P R : Fin ((D.H + 1) * (D.H + 2) ^ a) → AuxNs536 (aux_sym_7932 p) D.n (α ⊕ β))
    (hP : ∀ i, P i ∈ submoduleDef_45 p _ (aux_sym_7932 p) (D.τ ∘ .inl) (D.γ a) ∧ P i ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 D.k ∧
      R i ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 D.k ∧
      D.algHomDef_22 (P i - coeffDef_24 p (aux_sym_7932 p) D.n (D.u a) * R i) ∈ (𝒞 a ⊔ D.aux_decl_31) * D.aux_decl_369 D.k) :
    D.algHomDef_34 (D.T (∏ i, P i)) ∈ D.aux_sym_8607 (3 * a + 2) := by
  have hn := D.aux_sym_974
  have h31 : (3 * a + 1) % 3 = 1 := by omega
  have h3a : (3 * a + 1) / 3 = a := by omega
  have aux_sym_3375 := D.aux_sym_6574 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective
  obtain ⟨L, hL⟩ : ∃ L, L = (D.H + 1) * (D.H + 2) ^ a := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = D.H * (D.H + 2) ^ a := ⟨_, rfl⟩
  have hw : D.k + 1 ≤ D.aux_decl_97 ∧ (D.N + 1) * D.k ≤ D.aux_decl_97 ∧ (D.N + 1) * (D.k + 1) ≤ D.aux_decl_97 := by
    unfold aux_decl_97
    exact ⟨by nlinarith, Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _),
        Nat.mul_le_mul_right _ (Nat.le_succ _)⟩
  have h_step_35783 : L * D.aux_decl_97 ≤ D.aux_sym_9082 a := by
    have h1 := D.aux_le_lem_3246 ha
    have h2 : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : L * D.aux_decl_97 ≤ D.aux_decl_97 * ((D.H + 1) * (D.H + 2) ^ (a + 1)) := by
      rw [hL, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    omega
  have h_step_26664 := D.aux_le_lem_8944 ha.le
  have h_step_18892 : L * (D.k + 1) ≤ D.auxDef_2926 := by
    have := Nat.mul_le_mul_left L hw.1
    omega
  have hq : D.auxDef_2926 + (D.n * D.N + D.N + 1) ≤ D.c := by
    have h1 := D.aux_le_lem_9225
    have : D.auxDef_2926 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.auxDef_2926 :=
        Nat.le_mul_of_pos_left _ (by positivity)
    have := Nat.le_mul_of_pos_left (4 * (D.n + 1) *
        (D.n * D.N + 1) * D.auxDef_2926 + D.n * D.N + D.N + 1)
      (by omega : 0 < D.t + 1)
    omega
  have h_step_2421 : D.c ≤ D.k' := le_trans (Nat.le_self_pow (by norm_num) _) D.fld_2196
  obtain ⟨ub, aux_sym_1520⟩ : ∃ ub, ub = coeffDef_24 p (aux_sym_7932 p) D.n (β := β) (D.u a) := ⟨_, rfl⟩
  simp only [← aux_sym_1520] at hP
  have h_step_9433 : ub ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 1 := by
    rw [aux_sym_1520, aux_sym_5167.V.aux_sym_309.AuxNs3557.aux_lem_9284]
    exact AuxNs1013.aux_mem_lem_2213 hn _
  have h_step_3079 : ∀ (j : ℕ) W, D.T (ub ^ j * W) = ub ^ j * D.T W := by
    intro j W
    rw [aux_sym_1520, aux_sym_5167.V.aux_sym_309.AuxNs2723.aux_eq_lem_11635, ← map_pow, D.aux_sym_2474]
  have h_step_5935 : D.algHomDef_34 ub = aux_sym_2528 p _ (aux_sym_7932 p) (X (D.aux_sym_195 (3 * a + 1))) := by
    have aux_sym_7039 : D.aux_sym_195 (3 * a + 1) = .inl (.inl (D.u a)) := by
      simp only [aux_sym_195, h31, h3a, ↓reduceIte]
    rw [aux_sym_7039, aux_sym_1520, aux_sym_5167.V.aux_sym_309.AuxNs3557.aux_lem_9284, algHomDef_34, aux_sym_3375.2.2.2.1, rename_X]
  have h_step_20801 : D.aux_decl_369 D.k ≤ D.aux_decl_369 D.aux_decl_97 :=
      D.aux_le_lem_24 (by exact_mod_cast (Nat.le_succ _).trans hw.1)
  have hgen : ∀ {c : ℕ} {A : AuxNs536 (aux_sym_7932 p) D.n (α ⊕ β)}, A ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 c → (D.N + 1) * c ≤
      D.aux_decl_97 →
      D.algHomDef_22 A ∈ D.aux_decl_369 D.aux_decl_97 := fun hA h_step_19795 =>
    D.aux_le_lem_24 (by exact_mod_cast h_step_19795) (D.aux_sym_7800 hA)
  have aux_sym_9599 : ∀ i, ub * R i ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 ((D.k + 1 : ℕ) : ℝ) := fun i =>
    aux_sym_3449 (aux_sym_3570 h_step_9433 (hP i).2.2.1) (by push_cast; linarith)
  obtain ⟨W, hW, hdiff⟩ := D.prod_lem_72 (𝒞 a ⊔ D.aux_decl_31) (k := D.k) (w := D.aux_decl_97) ub h_step_9433 _ R
    (fun i => P i - ub * R i) (fun i => (hP i).2.2.1)
    (fun i => sub_mem (aux_sym_3449 (hP i).2.1 (by linarith))
        (aux_sym_3449 (aux_sym_9599 i) (by push_cast; linarith)))
    (fun i => by rw [show ub * R i + (P i - ub * R i) = P i by ring]; exact hgen (hP i).2.1 hw.2.1)
    (fun i => hgen (aux_sym_9599 i) hw.2.2) (fun i => (mul_le_mul' le_rfl h_step_20801 : _ ≤ _) (hP i).2.2.2) e
        ((D.H + 2) ^ a)
    (by rw [he]; ring)
  rw [Finset.prod_congr rfl fun i _ => show ub * R i + (P i - ub * R i) = P i by ring] at hdiff
  obtain ⟨A, hA⟩ : ∃ A, A = ∏ i, P i - ub ^ e * W := ⟨_, rfl⟩
  rw [← hA] at hdiff
  have hsplit : ∏ i, P i = ub ^ e * W + A := by rw [hA]; ring
  have h_step_36402 : ((L : ℕ) : ℝ) * D.k ≤ ((L * (D.k + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.le_succ _)
  have h_step_29732 : A ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 ((L * (D.k + 1) : ℕ) : ℝ) := by
    rw [hA]
    refine sub_mem (aux_sym_3449 (prod_mem_lem_11 _ fun i => (hP i).2.1)
        (by rw [← hL]; exact h_step_36402))
      (aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1507 h_step_9433 e) hW) ?_)
    rw [← hL]; push_cast; linarith
  have hB := D.mem_of_submodule_lem_73 𝒞 h𝒞 ha h_step_3455 h_step_18892 h_step_29732
    ((mul_le_mul' le_rfl (D.aux_le_lem_24 (by rw [← hL]; exact_mod_cast h_step_35783)) : _ ≤ _) hdiff)
  have h_step_25017 : ∀ x, x ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 D.k' → x ∈ submoduleDef_45 p _ (aux_sym_7932 p) D.τ (D.bound (3 * a + 1)) →
      x ∈ (Submodule.span (aux_sym_7932 p) {aux_sym_2528 p _ (aux_sym_7932 p) (X (D.aux_sym_195 (3 * a + 1))) ^ D.aux_sym_10904 (3 * a + 1)} ⊔
          D.submoduleDef_32 ⊔
        D.aux_sym_8607 (3 * a + 1)) * submoduleDef_45 p _ (aux_sym_7932 p) 1 D.k' → x ∈ D.aux_sym_8607 (3 * a + 2) := by
    intro x h1 h2 h3
    unfold aux_sym_8607 wittMvpolySubmoduleDef_24
    exact aux_sym_5167.aux_sym_10678.AuxNs2143.mem_of_submodule_lem_63 h1 h2 fun _ => h3
  have aux_sym_8921 : ∀ {d : ℝ} {F : AuxNs536 (aux_sym_7932 p) D.n (α ⊕ β)}, F ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 d → d ≤ D.auxDef_2926 →
      D.algHomDef_34 (D.T F) ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 D.k' := by
    intro d F hF hd
    have h1 := D.aux_sym_1176 1 1 _ F zero_le_one (fun _ => by simp) hF
    refine aux_sym_3449 (aux_sym_3375.1 1 _ _ (by rw [Pi.one_comp]; exact h1)) ?_
    have : ((D.auxDef_2926 + (D.n * D.N + D.N + 1) : ℕ) : ℝ) ≤ D.k' := by exact_mod_cast hq.trans h_step_2421
    push_cast at this ⊢
    linarith
  refine h_step_25017 _ (aux_sym_8921 (prod_mem_lem_11 _ fun i => (hP i).2.1) ?_) ?_ ?_
  · have : ((L * D.k : ℕ) : ℝ) ≤ D.auxDef_2926 := by
      exact_mod_cast (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans h_step_18892
    rw [← hL]; push_cast at this ⊢; linarith
  · have h1 := D.aux_sym_1176 (D.τ ∘ Sum.inl) D.t _ _ (Nat.cast_nonneg _) (fun l => D.fld_854 _)
      (prod_mem_lem_11 _ fun i => (hP i).1)
    refine aux_sym_3449 (aux_sym_3375.1 D.τ _ _ h1) (le_of_eq ?_)
    simp only [bound, h31, h3a, ↓reduceIte]
    push_cast
    ring
  · rw [hsplit, map_add, h_step_3079, map_add, map_mul, map_pow, h_step_5935,
      show D.aux_sym_10904 (3 * a + 1) = e by simp only [aux_sym_10904, h31, h3a, ↓reduceIte, he]]
    refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _))) (aux_sym_8921 hW ?_)) (mem_of_submodule_lem_53 (Nat.cast_nonneg _)
        (Submodule.mem_sup_right hB))
    have : ((L * (D.k + 1) : ℕ) : ℝ) ≤ D.auxDef_2926 := by exact_mod_cast h_step_18892
    rw [← hL]; push_cast at this ⊢; linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]

end AuxStruct29
end aux_sym_5167.AuxNs1036.AuxNs793

end

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs793
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10058
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxStruct29
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : AuxStruct29 p α β κ)

private theorem alg_hom_eq_lem_170 {r w : D.Field} (hr : r ∈ D.aux_decl_31)
    (hw : w ∈ D.aux_decl_369 D.auxDef_2926) :
    ∃ Q : AuxNs536 (aux_sym_7932 p) D.n α,
      algebraMap _ D.Field Q = algebraMap _ D.Field D.coeffDef_34 ^ D.auxDef_9520 * (r * w) ∧
      D.aux_sym_8958 Q ∈ (D.aux_sym_8607 0 ⊔ D.submoduleDef_32) * submoduleDef_45 p _ (aux_sym_7932 p) 1 (D.c ^ 2 : ℕ) := by
  have h4 : (D.n * D.N + 1) * D.auxDef_2926 ≤ D.c := by
    have e1 : (D.n * D.N + 1) * D.auxDef_2926 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.auxDef_2926 := by
      calc (D.n * D.N + 1) * D.auxDef_2926 = 1 * ((D.n * D.N + 1) * D.auxDef_2926) := (one_mul _).symm
        _ ≤ 4 * (D.n + 1) * ((D.n * D.N + 1) * D.auxDef_2926) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have e2 : 4 * (D.n + 1) * (D.n * D.N + 1) * D.auxDef_2926 ≤
        (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.auxDef_2926 + D.n * D.N + D.N + 1) :=
      calc _ ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.auxDef_2926 + D.n * D.N + D.N + 1 := by omega
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
    exact e1.trans (e2.trans D.aux_le_lem_9225)
  have h_step_3248 : D.k ≤ D.k' := by
    have h1 : D.k ≤ D.auxDef_2926 := by
      have hw : D.k ≤ D.aux_decl_97 := by
        unfold aux_decl_97
        calc D.k ≤ D.k + 1 := Nat.le_succ _
          _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : 1 ≤ (D.H + 2) ^ (2 * D.len) := Nat.one_le_pow _ _ (by omega)
      unfold auxDef_2926
      calc D.k ≤ D.aux_decl_97 := hw
        _ ≤ 2 * D.aux_decl_97 := by omega
        _ ≤ 2 * D.aux_decl_97 * (D.H + 2) ^ (2 * D.len) := Nat.le_mul_of_pos_right _ h2
    have h2 : D.auxDef_2926 ≤ (D.n * D.N + 1) * D.auxDef_2926 := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : D.c ≤ D.c ^ 3 := Nat.le_self_pow (by norm_num) _
    exact h1.trans (h2.trans (h4.trans (h3.trans D.fld_2196)))
  obtain ⟨Z, -, h_step_28710, aux_sym_5944⟩ := D.aux_lem_4896 hr h_step_3248
  obtain ⟨O, hO, h_step_25709⟩ := D.aux_lem_4706 hw
  refine ⟨Z * O, ?_, ?_⟩
  · rw [map_mul, h_step_28710, h_step_25709, auxDef_9520]; ring
  rw [map_mul]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_right aux_sym_5944) ?_
  have h_step_27837 : D.aux_sym_8958 O ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 ((D.n * D.N + 1) * D.auxDef_2926 : ℕ) :=
    ((D.aux_sym_6574 (fun a : α => ((Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)))
      (Sum.inl_injective.comp Sum.inl_injective)).1 1 _ O hO)
  refine aux_sym_5167.V.aux_sym_309.AuxNs2723.aux_sym_3449 h_step_27837 ?_
  have h5 : D.c ≤ D.c ^ 2 := Nat.le_self_pow (by norm_num) _
  exact_mod_cast h4.trans h5

theorem of_submodule_lem_7 (𝒞 : ℕ → Submodule (aux_sym_7932 p) D.Field) (h𝒞 : D.submodule_aux_3 𝒞) : D.AuxNs4199 𝒞 0 := by
  intro y hy Q hQ
  rw [pow_zero, pow_one, h𝒞.1, bot_sup_eq] at hy
  have hle : D.aux_decl_369 (D.aux_sym_9082 0) ≤ D.aux_decl_369 D.auxDef_2926 :=
    D.aux_le_lem_24 (by
      exact_mod_cast Nat.le_of_add_right_le (D.aux_le_lem_8944 (Nat.zero_le _)))
  obtain ⟨Q', hQ', hmem⟩ : ∃ Q' : AuxNs536 (aux_sym_7932 p) D.n α,
      algebraMap _ D.Field Q' = algebraMap _ D.Field D.coeffDef_34 ^ D.auxDef_9520 * y ∧
      D.aux_sym_8958 Q' ∈ (D.aux_sym_8607 0 ⊔ D.submoduleDef_32) * submoduleDef_45 p _ (aux_sym_7932 p) 1 (D.c ^ 2 : ℕ) := by
    refine Submodule.mul_induction_on hy (fun r hr w hw => D.alg_hom_eq_lem_170 hr (hle hw)) ?_
    rintro x z ⟨h_step_24266, hx, hQx⟩ ⟨aux_sym_2497, hz, hQz⟩
    exact ⟨h_step_24266 + aux_sym_2497, by rw [map_add, hx, hz, mul_add], by rw [map_add]; exact add_mem hQx hQz⟩
  have : Q = Q' := IsFractionRing.injective (AuxNs536 (aux_sym_7932 p) D.n α) D.Field (hQ.trans hQ'.symm)
  subst this
  simpa using hmem

end AuxStruct29
end aux_sym_5167.AuxNs1036.AuxNs793

end
