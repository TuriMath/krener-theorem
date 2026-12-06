import Mathlib
import Theorems.KrenerTheorem.A
import Theorems.KrenerTheorem.B

/-!
# Krener's theorem: statements A and B are equivalent

A works in `EuclideanSpace ℝ (Fin n)`, B in `Fin n → ℝ`; they are identified by the continuous
linear equivalence `e`. Everything (fields, brackets, trajectories, attainable sets, Lie
generation, topology) is transported along `e`, matching the pieces of A and B; neither statement
is proved on its own.
-/

open scoped ContDiff
open Set

namespace TuriMath.KrenerTheorem

open A (E)

noncomputable def e (n : ℕ) : E n ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ

/-! ### Attainable sets -/

/-- One piece of B's chain. -/
def BStep {n : ℕ} {U : Type} (f : (Fin n → ℝ) → U → (Fin n → ℝ)) (x p : Fin n → ℝ) : Prop :=
  ∃ u : U, ∃ t : ℝ, 0 ≤ t ∧ ∃ γ : ℝ → (Fin n → ℝ), γ 0 = x ∧ γ t = p ∧
    ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt γ (f (γ s) u) (Icc 0 t) s

theorem B_att_iff {n : ℕ} {U : Type} (f : (Fin n → ℝ) → U → (Fin n → ℝ)) (q p : Fin n → ℝ) :
    p ∈ B.Attainable f q ↔ Relation.ReflTransGen (BStep f) q p := by
  constructor
  · rintro ⟨k, u, t, x, ht, h0, hl, hi⟩
    have key : ∀ j : Fin (k + 1), Relation.ReflTransGen (BStep f) q (x j) := by
      intro j
      induction j using Fin.induction with
      | zero => rw [← h0]
      | succ i ih =>
        obtain ⟨γ, g0, g1, hγ⟩ := hi i
        exact ih.tail ⟨u i, t i, ht i, γ, g0, g1, hγ⟩
    simpa [hl] using key (Fin.last k)
  · intro h
    induction h with
    | refl => exact ⟨0, Fin.elim0, Fin.elim0, fun _ => q, fun i => i.elim0, rfl, rfl,
        fun i => i.elim0⟩
    | @tail b c _ hbc ih =>
      obtain ⟨k, u, t, x, ht, h0, hl, hi⟩ := ih
      obtain ⟨u0, t0, ht0, γ, g0, g1, hγ⟩ := hbc
      refine ⟨k + 1, Fin.snoc (α := fun _ => U) u u0, Fin.snoc (α := fun _ => ℝ) t t0,
        Fin.snoc (α := fun _ => Fin n → ℝ) x c, ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using ht0
        · simpa using ht j
      · have : (0 : Fin (k + 2)) = Fin.castSucc 0 := rfl
        rw [this, Fin.snoc_castSucc, h0]
      · simp
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · refine ⟨γ, ?_, ?_, ?_⟩
          · simpa [hl] using g0
          · simpa using g1
          · simpa using hγ
        · obtain ⟨γ', a0, a1, ha⟩ := hi j
          refine ⟨γ', ?_, ?_, ?_⟩
          · simpa using a0
          · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using a1
          · simpa using ha

/-- Transport of a piece. -/
theorem bstep_iff {n : ℕ} {U : Type} (f : E n → U → E n) (f' : (Fin n → ℝ) → U → (Fin n → ℝ))
    (hf : ∀ x u, f' x u = e n (f ((e n).symm x) u)) (x p : E n) :
    BStep f' (e n x) (e n p) ↔ A.Step f x p := by
  constructor
  · rintro ⟨u, t, ht, γ, g0, g1, hγ⟩
    refine ⟨u, t, ht, fun s => (e n).symm (γ s), by simp [g0], by simp [g1], fun s hs => ?_⟩
    have := ((e n).symm.hasFDerivAt (x := γ s)).comp_hasDerivWithinAt s (hγ s hs)
    refine HasDerivWithinAt.congr_deriv this ?_
    simp [hf]
  · rintro ⟨u, t, ht, γ, g0, g1, hγ⟩
    refine ⟨u, t, ht, fun s => e n (γ s), by simp [g0], by simp [g1], fun s hs => ?_⟩
    have := ((e n).hasFDerivAt (x := γ s)).comp_hasDerivWithinAt s (hγ s hs)
    refine HasDerivWithinAt.congr_deriv this ?_
    simp [hf]

theorem rtg_iff {n : ℕ} {U : Type} (f : E n → U → E n) (f' : (Fin n → ℝ) → U → (Fin n → ℝ))
    (hf : ∀ x u, f' x u = e n (f ((e n).symm x) u)) (a : E n) (y : Fin n → ℝ) :
    Relation.ReflTransGen (BStep f') (e n a) y ↔
      Relation.ReflTransGen (A.Step f) a ((e n).symm y) := by
  constructor
  · intro h
    induction h with
    | refl => rw [ContinuousLinearEquiv.symm_apply_apply]
    | @tail b c _ hbc ih =>
      refine ih.tail ?_
      rw [← bstep_iff f f' hf]
      simpa using hbc
  · intro h
    have : y = e n ((e n).symm y) := by simp
    rw [this]
    generalize (e n).symm y = z at h ⊢
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      exact ih.tail ((bstep_iff f f' hf b c).2 hbc)

theorem att_image {n : ℕ} {U : Type} (f : E n → U → E n) (f' : (Fin n → ℝ) → U → (Fin n → ℝ))
    (hf : ∀ x u, f' x u = e n (f ((e n).symm x) u)) (q : E n) :
    B.Attainable f' (e n q) = e n '' A.Attainable f q := by
  ext y
  rw [B_att_iff, rtg_iff f f' hf]
  constructor
  · intro h; exact ⟨_, h, by simp⟩
  · rintro ⟨p, hp, rfl⟩; simpa using (show Relation.ReflTransGen (A.Step f) q p from hp)

/-! ### Smoothness -/

theorem smooth_iff {n : ℕ} {U : Type} (f : E n → U → E n) (f' : (Fin n → ℝ) → U → (Fin n → ℝ))
    (hf : ∀ x u, f' x u = e n (f ((e n).symm x) u)) :
    (∀ u, ContDiff ℝ ∞ (fun x => f x u)) ↔ (∀ u, ContDiff ℝ ∞ (fun x => f' x u)) := by
  constructor
  · intro h u
    have : (fun x => f' x u) = fun x => e n (f ((e n).symm x) u) := funext fun x => hf x u
    rw [this]
    exact (e n).contDiff.comp ((h u).comp (e n).symm.contDiff)
  · intro h u
    have : (fun x => f x u) = fun x => (e n).symm (f' (e n x) u) := by
      funext x; simp [hf]
    rw [this]
    exact (e n).symm.contDiff.comp ((h u).comp (e n).contDiff)

/-! ### Lie generation -/

/-- Iterated brackets, on the A side. -/
inductive IterA {n : ℕ} {U : Type} (f : E n → U → E n) : (E n → E n) → Prop
  | gen (u : U) : IterA f (fun x => f x u)
  | bracket {g₁ g₂ : E n → E n} :
      IterA f g₁ → IterA f g₂ → IterA f (VectorField.lieBracket ℝ g₁ g₂)

theorem iterA_smooth {n : ℕ} {U : Type} (f : E n → U → E n)
    (hf : ∀ u, ContDiff ℝ ∞ (fun x => f x u)) {g : E n → E n} (h : IterA f g) :
    ContDiff ℝ ∞ g := by
  induction h with
  | gen u => exact hf u
  | bracket _ _ ih1 ih2 =>
    exact ih1.lieBracket_vectorField ih2 (by simp)

theorem span_iterA_smooth {n : ℕ} {U : Type} (f : E n → U → E n)
    (hf : ∀ u, ContDiff ℝ ∞ (fun x => f x u)) {V : E n → E n}
    (hV : V ∈ Submodule.span ℝ {g | IterA f g}) : ContDiff ℝ ∞ V := by
  induction hV using Submodule.span_induction with
  | mem g hg => exact iterA_smooth f hf hg
  | zero => exact contDiff_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.const_smul a

theorem span_iterA_closed {n : ℕ} {U : Type} (f : E n → U → E n)
    (hf : ∀ u, ContDiff ℝ ∞ (fun x => f x u)) {V W : E n → E n}
    (hV : V ∈ Submodule.span ℝ {g | IterA f g}) (hW : W ∈ Submodule.span ℝ {g | IterA f g}) :
    VectorField.lieBracket ℝ V W ∈ Submodule.span ℝ {g | IterA f g} := by
  have c1 : ∀ V, IterA f V → ∀ W ∈ Submodule.span ℝ {g | IterA f g},
      VectorField.lieBracket ℝ V W ∈ Submodule.span ℝ {g | IterA f g} := by
    intro V hV W hW
    have hVd : Differentiable ℝ V :=
      (iterA_smooth f hf hV).differentiable (by simp)
    induction hW using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span (IterA.bracket hV hg)
    | zero => rw [VectorField.lieBracket_zero_right]; exact Submodule.zero_mem _
    | add x y hx hy ihx ihy =>
      have dx := (span_iterA_smooth f hf hx).differentiable (by simp)
      have dy := (span_iterA_smooth f hf hy).differentiable (by simp)
      have : VectorField.lieBracket ℝ V (x + y) =
          VectorField.lieBracket ℝ V x + VectorField.lieBracket ℝ V y := by
        funext z
        exact VectorField.lieBracket_add_right (dx z) (dy z)
      rw [this]; exact Submodule.add_mem _ ihx ihy
    | smul a x hx ihx =>
      have dx := (span_iterA_smooth f hf hx).differentiable (by simp)
      have : VectorField.lieBracket ℝ V (a • x) = a • VectorField.lieBracket ℝ V x := by
        funext z
        exact VectorField.lieBracket_const_smul_right (dx z)
      rw [this]; exact Submodule.smul_mem _ _ ihx
  induction hV using Submodule.span_induction with
  | mem g hg => exact c1 g hg W hW
  | zero => rw [VectorField.lieBracket_zero_left]; exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    have dx := (span_iterA_smooth f hf hx).differentiable (by simp)
    have dy := (span_iterA_smooth f hf hy).differentiable (by simp)
    have : VectorField.lieBracket ℝ (x + y) W =
        VectorField.lieBracket ℝ x W + VectorField.lieBracket ℝ y W := by
      funext z
      exact VectorField.lieBracket_add_left (dx z) (dy z)
    rw [this]; exact Submodule.add_mem _ ihx ihy
  | smul a x hx ihx =>
    have dx := (span_iterA_smooth f hf hx).differentiable (by simp)
    have : VectorField.lieBracket ℝ (a • x) W = a • VectorField.lieBracket ℝ x W := by
      funext z
      exact VectorField.lieBracket_const_smul_left (dx z)
    rw [this]; exact Submodule.smul_mem _ _ ihx

theorem lieGen_eq {n : ℕ} {U : Type} (f : E n → U → E n)
    (hf : ∀ u, ContDiff ℝ ∞ (fun x => f x u)) :
    A.LieGen (Set.range (fun u : U => fun x => f x u)) = Submodule.span ℝ {g | IterA f g} := by
  apply le_antisymm
  · apply sInf_le
    refine ⟨?_, fun V hV W hW => span_iterA_closed f hf hV hW⟩
    rintro _ ⟨u, rfl⟩
    exact Submodule.subset_span (IterA.gen u)
  · rw [Submodule.span_le]
    intro g hg
    rw [SetLike.mem_coe, A.LieGen, Submodule.mem_sInf]
    intro S hS
    induction hg with
    | gen u => exact hS.1 ⟨u, rfl⟩
    | bracket _ _ ih1 ih2 => exact hS.2 _ ih1 _ ih2

/-- Conjugation of a field on `E n` to a field on `Fin n → ℝ`. -/
noncomputable def Φ {n : ℕ} (V : E n → E n) : (Fin n → ℝ) → (Fin n → ℝ) :=
  fun x => e n (V ((e n).symm x))

theorem Φ_bracket {n : ℕ} (V W : E n → E n) :
    VectorField.lieBracket ℝ (Φ V) (Φ W) = Φ (VectorField.lieBracket ℝ V W) := by
  funext x
  have h1 : ∀ V : E n → E n, fderiv ℝ (Φ V) x =
      ((e n : E n →L[ℝ] (Fin n → ℝ)).comp (fderiv ℝ V ((e n).symm x))).comp
        ((e n).symm : (Fin n → ℝ) →L[ℝ] E n) := by
    intro V
    have : Φ V = (e n) ∘ (V ∘ (e n).symm) := rfl
    rw [this, ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv]
    rfl
  simp only [VectorField.lieBracket_eq, Φ, h1]
  simp

theorem iterB_iff {n : ℕ} {U : Type} (f : E n → U → E n) (f' : (Fin n → ℝ) → U → (Fin n → ℝ))
    (hf : ∀ x u, f' x u = e n (f ((e n).symm x) u)) (g' : (Fin n → ℝ) → (Fin n → ℝ)) :
    B.IsIterBracket f' g' ↔ ∃ g, IterA f g ∧ Φ g = g' := by
  constructor
  · intro h
    induction h with
    | gen u => exact ⟨_, IterA.gen u, funext fun x => (hf x u).symm⟩
    | bracket _ _ ih1 ih2 =>
      obtain ⟨g1, h1, rfl⟩ := ih1
      obtain ⟨g2, h2, rfl⟩ := ih2
      exact ⟨_, IterA.bracket h1 h2, (Φ_bracket g1 g2).symm⟩
  · rintro ⟨g, hg, rfl⟩
    induction hg with
    | gen u =>
      have : Φ (fun x => f x u) = fun x => f' x u := funext fun x => (hf x u).symm
      rw [this]; exact B.IsIterBracket.gen u
    | bracket _ _ ih1 ih2 =>
      rw [← Φ_bracket]; exact B.IsIterBracket.bracket ih1 ih2

theorem span_top_iff {n : ℕ} {U : Type} (f : E n → U → E n) (f' : (Fin n → ℝ) → U → (Fin n → ℝ))
    (hf : ∀ x u, f' x u = e n (f ((e n).symm x) u)) (hsm : ∀ u, ContDiff ℝ ∞ (fun x => f x u))
    (q : E n) :
    (∀ v : E n, ∃ g ∈ A.LieGen (Set.range (fun u : U => fun x => f x u)), g q = v) ↔
      Submodule.span ℝ {v | ∃ g, B.IsIterBracket f' g ∧ g (e n q) = v} = ⊤ := by
  rw [lieGen_eq f hsm]
  have himg : {v | ∃ g, B.IsIterBracket f' g ∧ g (e n q) = v} =
      (e n : E n →ₗ[ℝ] (Fin n → ℝ)) '' {v | ∃ g, IterA f g ∧ g q = v} := by
    ext v
    simp only [mem_ofPred_eq, mem_image, iterB_iff f f' hf]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨g q, ⟨g, hg, rfl⟩, by simp [Φ]⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨Φ g, ⟨g, hg, rfl⟩, by simp [Φ]⟩
  rw [himg, ← Submodule.map_span]
  set S : Set (E n) := {v | ∃ g, IterA f g ∧ g q = v} with hSdef
  have hS : S = (LinearMap.proj (R := ℝ) (φ := fun _ : E n => E n) q) ''
      {g | IterA f g} := by
    ext v; simp [hSdef]
  have h1 : Submodule.span ℝ S = (Submodule.span ℝ {g | IterA f g}).map
      (LinearMap.proj (R := ℝ) (φ := fun _ : E n => E n) q) := by
    rw [hS, Submodule.map_span]
  have h2 : (∀ v : E n, ∃ g ∈ Submodule.span ℝ {g | IterA f g}, g q = v) ↔
      Submodule.span ℝ S = ⊤ := by
    rw [h1, Submodule.eq_top_iff']
    simp [Submodule.mem_map]
  rw [h2]
  symm
  constructor
  · intro h
    rw [Submodule.eq_top_iff']
    intro v
    have hv : (e n : E n →ₗ[ℝ] (Fin n → ℝ)) v ∈ (Submodule.span ℝ S).map
        (e n : E n →ₗ[ℝ] (Fin n → ℝ)) := by rw [h]; trivial
    obtain ⟨w, hw, hwe⟩ := Submodule.mem_map.1 hv
    have : w = v := (e n).injective hwe
    rwa [← this]
  · intro h
    rw [h, Submodule.map_top, LinearMap.range_eq_top]
    exact (e n).surjective

theorem top_iff {n : ℕ} {U : Type} (f : E n → U → E n) (f' : (Fin n → ℝ) → U → (Fin n → ℝ))
    (hf : ∀ x u, f' x u = e n (f ((e n).symm x) u)) (q : E n) :
    q ∈ closure (interior (A.Attainable f q)) ↔
      e n q ∈ closure (interior (B.Attainable f' (e n q))) := by
  rw [att_image f f' hf]
  have key : ⇑(e n).toHomeomorph = ⇑(e n) := rfl
  rw [← key, ← (e n).toHomeomorph.image_interior, ← (e n).toHomeomorph.image_closure]
  exact ((e n).toHomeomorph.injective.mem_set_image).symm

theorem iter_nonempty {n : ℕ} {U : Type} (f : (Fin n → ℝ) → U → (Fin n → ℝ))
    {g : (Fin n → ℝ) → (Fin n → ℝ)} (h : B.IsIterBracket f g) : Nonempty U := by
  induction h with
  | gen u => exact ⟨u⟩
  | bracket _ _ ih _ => exact ih

/-- **Statements A and B are equivalent.** -/
theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA n U f' q hf' hspan
    obtain ⟨q0, rfl⟩ := (e n).surjective q
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · -- n = 0: the space is a point
      have hsub : Subsingleton (Fin 0 → ℝ) := inferInstance
      have hq : e 0 q0 ∈ B.Attainable f' (e 0 q0) := by
        rw [B_att_iff]
      have : B.Attainable f' (e 0 q0) = univ :=
        eq_univ_of_forall fun p => by rwa [Subsingleton.elim p (e 0 q0)]
      rw [this, interior_univ, closure_univ]; exact mem_univ _
    · by_cases hU : Nonempty U
      · set f : E n → U → E n := fun x u => (e n).symm (f' (e n x) u) with hfdef
        have hrel : ∀ x u, f' x u = e n (f ((e n).symm x) u) := by
          intro x u; simp [hfdef]
        have hsm := (smooth_iff f f' hrel).2 hf'
        have := hA n hn U f hsm q0 ((span_top_iff f f' hrel hsm q0).2 hspan)
        exact (top_iff f f' hrel q0).1 this
      · exfalso
        have hempty : {v | ∃ g, B.IsIterBracket f' g ∧ g (e n q0) = v} = ∅ := by
          ext v
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨g, hg, _⟩
          exact hU (iter_nonempty f' hg)
        rw [hempty, Submodule.span_empty] at hspan
        have h1 : (fun _ => (1 : ℝ) : Fin n → ℝ) ∈ (⊥ : Submodule ℝ (Fin n → ℝ)) := by
          rw [hspan]; trivial
        rw [Submodule.mem_bot] at h1
        have := congrFun h1 ⟨0, hn⟩
        simp at this
  · intro hB n hn U _ f hf q hq
    set f' : (Fin n → ℝ) → U → (Fin n → ℝ) := fun x u => e n (f ((e n).symm x) u) with hf'def
    have hrel : ∀ x u, f' x u = e n (f ((e n).symm x) u) := fun _ _ => rfl
    have := hB n U f' (e n q) ((smooth_iff f f' hrel).1 hf)
      ((span_top_iff f f' hrel hf q).1 hq)
    exact (top_iff f f' hrel q).2 this

end TuriMath.KrenerTheorem
